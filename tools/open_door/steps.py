# SPDX-License-Identifier: Apache-2.0
"""Each path of Paths.lean as ONE step: python3 -B -m tools.open_door.steps --function f --out work, after `paths` and `plain`.

Translate the generated Paths/Plain dialect to kernel checked path steps.

Read pathK namespaces only (auxiliary fragments do not have Plain projections).
The projection theorems supply the instruction semantics. Keep expressions in
the initial state and load arguments, and remember how each rewrite was proved.
A demand from a premise or the output emits just the required facts, in order.
Each load names the memory at its own program point. Aliasing is unrestricted.
"""
import argparse
import re
from pathlib import Path

HEADER = """module
public import OpenDoor.FN.Plain
public import CertiFFI.Card.Entry.CallSafety.CompareValue

@[expose] public noncomputable section
namespace OpenDoor.FN.Steps.FN
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Release.Export
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private theorem narrow32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by simp
private theorem narrow8 (x : BitVec 8) : (x.setWidth 64).setWidth 32 = x.setWidth 32 := by simp
private theorem zeroOff : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem snapEq {x : StateSnap} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (hg : x.g = g) (hsp : x.sp = sp) (hfl : x.fl = fl) (hV : x.V = V) :
    x = ⟨g, sp, fl, V⟩ := by
  cases x; cases hg; cases hsp; cases hfl; cases hV; rfl
"""

HELPERS = {
    "ccmp": """private theorem whenFalse (b : Bool) {cc arm n : BitVec 4} {q : Prop} [Decidable q]
    (yes : condHolds cc arm = decide q) (no : condHolds cc n = false) :
    condHolds cc (if b then arm else n) = decide (b = true ∧ q) := by
  cases b <;> simp [yes, no]

private theorem whenTrue (b : Bool) {cc arm n : BitVec 4} {q : Prop} [Decidable q]
    (yes : condHolds cc arm = decide q) (no : condHolds cc n = true) :
    condHolds cc (if b then arm else n) = decide (b = false ∨ q) := by
  cases b <;> simp [yes, no]""",
    "keepAt": """private theorem keepAt {v u : Vector (BitVec 64) 31} {i j : Nat}
    {x y : BitVec 64} (hj : j < 31) (h : u = v.setIfInBounds i x)
    (ne : i ≠ j) (old : v[j] = y) : u[j] = y := by
  rw [h, Vector.getElem_setIfInBounds_ne _ ne, old]

private theorem sameAt {v u : Vector (BitVec 64) 31} {j : Nat}
    {y : BitVec 64} (hj : j < 31) (h : u = v) (old : v[j] = y) : u[j] = y := by
  rw [h, old]""",
    "uxtw": """open IsaWitness.Release.Export.Entry.CallSafety.CompareValue (slice small)
private theorem uxtw {s : Nat} (hs : s ≤ 4) (v : BitVec 64) :
    AddSubExtend.regValue (AddSubExtend.kind 2) s v =
      ((v.setWidth 32).setWidth 64) <<< s := by
  rw [← slice (by omega)]
  rcases small hs with rfl | rfl | rfl | rfl | rfl <;> rfl""",
    "lowInt": """private theorem lowInt (z : Int) :
    ArmFull.Functions.integer_subrange z 63 0 = BitVec.ofInt 64 z := by
  change (BitVec.ofInt 65 z).extractLsb' 0 64 = _
  rw [CompareValue.lowPart 64 (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega""",
    "readW32": """private theorem readW32 (g : Vector (BitVec 64) 31) (r : BitVec 5) (h : r.toNat < 31) :
    KitL1.rd32G r g = g[r.toNat].setWidth 32 := by
  rw [FlagValue.readW, ← FlagValue.readX, WordResult.read64 _ _ h, CompareValue.lowValue]""",
    "smull": """private theorem smull (g : Vector (BitVec 64) 31) (m n d : BitVec 5)
    (hm : m.toNat < 31) (hn : n.toNat < 31) :
    mulVal (Multiply.Smaddl.op ⟨m,31,n,d⟩) (Multiply.Smaddl.operands ⟨m,31,n,d⟩) g =
      ((g[n.toNat].setWidth 32).signExtend 64) * ((g[m.toNat].setWidth 32).signExtend 64) := by
  change ArmFull.Functions.integer_subrange
    (0 + (KitL1.rd32G n g).toInt * (KitL1.rd32G m g).toInt) 63 0 = _
  rw [Int.zero_add, lowInt, BitVec.ofInt_mul, readW32 _ _ hn, readW32 _ _ hm]
  rfl""",
    "msubX": """private theorem msubX (g : Vector (BitVec 64) 31) (m a n d : BitVec 5)
    (hm : m.toNat < 31) (ha : a.toNat < 31) (hn : n.toNat < 31) :
    mulVal (Multiply.Msub.op ⟨1,m,a,n,d⟩) (Multiply.Msub.operands ⟨1,m,a,n,d⟩) g =
      g[a.toNat] - g[n.toNat] * g[m.toNat] := by
  change ArmFull.Functions.integer_subrange
    (((KitL1.rd64G a g).toNat : Int) - (KitL1.rd64G n g).toNat * (KitL1.rd64G m g).toNat) 63 0 = _
  rw [lowInt, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul,
      WordResult.read64 _ _ ha, WordResult.read64 _ _ hn, WordResult.read64 _ _ hm]
  simp [BitVec.ofInt_natCast, BitVec.sub_eq_add_neg] <;> rfl""",
    "udivX": """private theorem udivX (g : Vector (BitVec 64) 31) (m n d : BitVec 5)
    (hm : m.toNat < 31) (hn : n.toNat < 31) :
    CertiFFI.Card.Walk.Divide.value true (Divide.Udiv.operands ⟨1,m,n,d⟩) g =
      g[n.toNat] / g[m.toNat] := by
  change KitL1.rd64G n g / KitL1.rd64G m g = _
  rw [WordResult.read64 _ _ hn, WordResult.read64 _ _ hm]""",
    "clzX": """private theorem clzX (g : Vector (BitVec 64) 31) (n d : BitVec 5) (hn : n.toNat < 31) :
    IsaWitness.Release.Export.TwoRunClz.clzV g ⟨1,n,d⟩ =
      IsaWitness.Release.Export.TwoRunClz.zeros64 g[n.toNat] := by
  change IsaWitness.Release.Export.TwoRunClz.zeros64 (KitL1.rd64G n g) = _
  rw [WordResult.read64 _ _ hn]""",
    "bicLSR": """private theorem bicLSR (g : Vector (BitVec 64) 31) (m : BitVec 5) (k : BitVec 6) (n d : BitVec 5)
    (hm : m.toNat < 31) (hn : n.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND true (LogicalShift.Bic.operands ⟨1,1,m,k,n,d⟩) (KitL1.onGpr g)).1 =
      g[n.toNat] &&& ~~~(g[m.toNat] >>> k.toNat) := by
  change KitL1.rd64G n g &&& ~~~(VariableShift.shift .ShiftType_LSR (KitL1.rd64G m g) k.toNat) = _
  rw [WordResult.read64 _ _ hn, WordResult.read64 _ _ hm]
  cases k.toNat with
  | zero =>
    change _ &&& ~~~(g[m.toNat] <<< (0 : Nat)) = _
    rw [BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]
  | succ => rfl""",
    "orrImmX": """private theorem orrImmX (g : Vector (BitVec 64) 31) (n : BitVec 5) (hn : n.toNat < 31)
    (mask : BitVec 64) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_ORR n mask g) 64 =
      g[n.toNat] ||| mask := by
  change (KitL1.rd64G n g ||| mask).setWidth 64 = _
  rw [BitVec.setWidth_eq, WordResult.read64 _ _ hn]""",
}

SELF = 'Vector.getElem_setIfInBounds_self'
NE = 'Vector.getElem_setIfInBounds_ne _ (by decide)'
FIELD = re.compile(r'@\.(g\[\d+\]|sp|fl|V)(\.setWidth 32)?')


def check(cond, why):
    if not cond:
        raise ValueError(why)


def match(pattern, s):
    m = re.fullmatch(pattern, s, re.S)
    check(m, 'unrecognized ' + s)
    return m.groups()


def strip(s):
    while s.startswith('(') and s.endswith(')'):
        depth = 0
        for c in s[:-1]:
            depth += (c == '(') - (c == ')')
            if depth == 0:
                return s
        s = s[1:-1]
    return s


def atom(s):
    if re.fullmatch(r'[\w.#\[\]]+', s) or strip(s) != s:
        return s
    return '(' + s + ')'


def before_dot(s):
    """A number such as 5#64 needs brackets in front of a dot."""
    return '(' + s + ')' if re.fullmatch(r'\d+(?:#\d+)?', s) else atom(s)


def rw(rs):
    return 'rw [' + ', '.join(rs) + ']'


# The kernel checks every decoded Rd with a private equality.
DEST = re.compile(r'\.setIfInBounds (\([\w.]+\.operands \(?⟨[\d, ]+,\s*(\d+)⟩\)?\)\.Rd\.toNat) ')


def writes(g):
    g = strip(g)
    if g == '@.g':
        return {}
    if g.startswith('('):
        # A pair writes two registers, with a new base address three.
        before, a, x = match(r'\((.+)\)\.setIfInBounds (\d+) (.+)', g)
        updates = writes(before)
        check(updates and a not in updates, 'duplicate destination')
        return {**updates, a: strip(x)}
    dest = DEST.search(g)
    if dest:
        g = g[:dest.start(1)] + dest[2] + g[dest.end(1):]
    a, x = match(r'@\.g\.setIfInBounds (\d+) (.+)', g)
    return {a: strip(x)}


def reg(j):
    return f'g[{j}]'


def fieldname(i, k):
    return k.replace('[', '_').replace(']', '') + '_' + i


def arguments(s):
    """Plain prints function arguments as atoms or parenthesized expressions."""
    depth, start = 0, 0
    for i, c in enumerate(s):
        depth += (c in '(⟨[') - (c in ')⟩]')
        check(depth >= 0, 'unbalanced expression ' + s)
        if c == ' ' and not depth:
            yield s[start:i]
            start = i+1
    check(depth == 0, 'unbalanced expression ' + s)
    yield s[start:]


CC = 'eq ne hs lo mi pl vs vc hi ls ge lt gt le'.split()
TESTS = {
    'sub': ['A = B','A ≠ B','B ≤ A','A < B','(A - B).toInt < 0','0 ≤ (A - B).toInt',
            'BitVec.ssubOverflow A B = true','¬BitVec.ssubOverflow A B = true',
            'B < A','A ≤ B','B.toInt ≤ A.toInt','A.toInt < B.toInt',
            'B.toInt < A.toInt','A.toInt ≤ B.toInt'],
    'add': ['A + B = 0','A + B ≠ 0','A + B < A','A ≤ A + B',
            '(A + B).toInt < 0','0 ≤ (A + B).toInt',
            'BitVec.saddOverflow A B = true','¬BitVec.saddOverflow A B = true',
            'A + B < A ∧ A + B ≠ 0','A ≤ A + B ∨ A + B = 0',
            '0 ≤ A.toInt + B.toInt','A.toInt + B.toInt < 0',
            '0 < A.toInt + B.toInt','A.toInt + B.toInt ≤ 0'],
    'and': ['A = 0','A ≠ 0','False','True','A.toInt < 0','0 ≤ A.toInt',
            'False','True','False','True','0 ≤ A.toInt','A.toInt < 0',
            '0 < A.toInt','A.toInt ≤ 0']
}


def comparison(flags, code):
    cc = int(code)
    if not flags.startswith('some '):
        return None
    if cc in (14, 15):
        return 'True', f'(CompareValue.always {flags[5:]}).{cc-13}'
    check(0 <= cc < 14, 'invalid condition code')
    # Conditional comparison. The concrete fallback truth value is checked
    # by the kernel, independently of this decoding.
    choice = re.fullmatch(r'if (.+) then (\(?FlagValue\.arithmetic .+?) else (\d+)#4', strip(flags[5:]))
    if choice:
        first, arm, fallback = choice.groups()
        second = comparison('some ' + atom(strip(arm)), code)
        if not second:
            return None
        q, lemma = second
        n,z,c,v = [bool(int(fallback) & mask) for mask in (8,4,2,1)]
        holds = [z,c,n,v,c and not z,n == v,not z and n == v][cc//2] != bool(cc % 2)
        op = 'false ∨' if holds else 'true ∧'
        proof = f'when{holds} {atom(first)} (n := {fallback}#4) ({lemma}) (by decide +kernel)'
        return f'{atom(first)} = {op} ({q})', proof
    parts = list(arguments(strip(flags[5:])))
    if parts[0] == 'FlagValue.arithmetic' and len(parts) == 4 and parts[1] in ('true','false'):
        kind = 'sub' if parts[1] == 'true' else 'add'
        args = parts[2:]
    elif parts[0] == 'FlagValue.logical' and len(parts) == 2:
        kind, args = 'and', parts[1:]
    else:
        return None
    test = re.sub(r'\b[AB]\b', lambda m: args[int(m[0]=='B')], TESTS[kind][cc])
    test = re.sub(r'(\d+#\d+)\.toInt', r'(\1).toInt', test)
    lemma = f'CompareValue.{kind}_{CC[cc]} (by first | left; rfl | right; rfl) ' + ' '.join(args)
    return test, lemma


class PathProof:
    def __init__(self, name, paths, plain):
        self.name = name
        self.where = 'body'
        self.defs, self.facts = ['\nnamespace ' + name], []
        self.terms = {}
        self.recipes, self.used = {}, set()
        self.states = {'t': ''}
        self.values = {'t': {k: 't.' + k for k in ['V', 'fl', 'sp'] + [reg(str(j)) for j in range(31)]}}
        self.history, self.changed = [], {}
        self.helpers = set()
        self.vectors = {'t': 't.g'}
        self.raw = {}
        self.destinations = {}
        self.premises, self.obligations = {}, []
        self.paths, self.plain = paths, plain

    def definition(self, name, ty, rhs):
        args = ['t'] + [a for a in self.inputs if re.search(rf'\b{a}\b', rhs)]
        decl = ' '.join(['(t : StateSnap)'] + [self.inputs[a] for a in args[1:]])
        if not re.search(r'\bt\b', rhs):
            decl = decl.replace('(t : StateSnap)', '(_t : StateSnap)')
        # The image parameter is transitive through named values and memories.
        if re.search(r'\bimg\b', rhs):
            args.insert(0, 'img')
            decl = '(img : Image) ' + decl
        self.defs.append(f'\ndef {name} {decl} : {ty} :=\n  {rhs}')
        return name + ' ' + ' '.join(args), decl

    def need(self, fact):
        # First what a fact rests on, then the fact. A loop, for a path may
        # have more instructions than Python allows nested calls.
        todo = [(fact, False)]
        while todo:
            fact, ready = todo.pop()
            if fact not in self.recipes or fact in self.used:
                continue
            lhs, rhs, steps, unfold = self.recipes[fact]
            if not ready:
                todo.append((fact, True))
                todo.extend((dep, False) for dep in reversed(steps))
                continue
            if fact in self.terms:
                self.facts.append(f'  have {fact} := {self.terms[fact]}')
            else:
                self.facts.append(f'  have {fact} : {lhs} = {rhs} := by ' + rw(steps) + unfold)
            self.used.add(fact)

    def scalar(self, expr, prev):
        """Specialize the vector lemmas at the encoded register numbers.
        Each generated statement is rechecked against the original expression."""
        fields = re.search(r'⟨([\d, ]+)⟩', expr)
        if not fields or '@.g' not in expr:
            return None
        args = fields[1].split(', ')
        mask = None
        use_vector = False
        if expr.startswith('mulVal (Multiply.Smaddl.op') and args[1] == '31':
            m, _, n, d = args
            op, args, reads = 'smull', [m,n,d], [m,n]
            out = f'((@.g[{n}].setWidth 32).signExtend 64) * ((@.g[{m}].setWidth 32).signExtend 64)'
            self.helpers.update(['lowInt','readW32'])
            use_vector = True
        elif expr.startswith('mulVal (Multiply.Msub.op') and args[0] == '1':
            _, m, a, n, d = args
            op, args, reads = 'msubX', [m,a,n,d], [m,a,n]
            out = f'@.g[{a}] - @.g[{n}] * @.g[{m}]'
            self.helpers.add('lowInt')
        elif 'Divide.value true (Divide.Udiv.operands' in expr and args[0] == '1':
            _, m,n,d = args
            op, args, reads = 'udivX', [m,n,d], [m,n]
            out = f'@.g[{n}] / @.g[{m}]'
        elif 'TwoRunClz.clzV' in expr and args[0] == '1':
            _,n,d = args
            op, args, reads = 'clzX', [n,d], [n]
            out = f'IsaWitness.Release.Export.TwoRunClz.zeros64 @.g[{n}]'
        elif 'LogicalShift.Bic.operands' in expr and args[:2] == ['1','1']:
            _,_,m,k,n,d = args
            op, args, reads = 'bicLSR', [m,k,n,d], [m,n]
            out = f'@.g[{n}] &&& ~~~(@.g[{m}] >>> {k})'
        elif 'logicalImmG .LogicalOp_ORR' in expr and args[0] == '1':
            _,N,r,s,n,d = args
            # DecodeBitMasks, 64-bit ORR immediate. Check the constant by kernel reduction.
            length = (64*int(N) + 63-int(s)).bit_length()-1
            if length < 1:
                return None
            width = 1 << length
            rot = int(r) % width
            ones = (1 << (int(s)%width+1))-1
            block = ((ones >> rot) | (ones << (width-rot))) % (1 << width)
            mask = sum(block << b for b in range(0,64,width))
            op, args, reads = 'orrImmX', [n], [n]
            out = f'@.g[{n}] ||| {mask}#64'
        else:
            return None
        if '31' in reads:
            return None
        self.helpers.add(op)
        proof = f'{op} v ' + ' '.join(args) + ' (by decide)'*len(reads)
        if mask is not None:
            term = re.search(r'\(\(LogicalImm.masks .*\)\.1', expr)[0]
            proof = (f'by\n  have mask : @Eq (BitVec 64) {term}  {mask}#64 := by apply BitVec.eq_of_toNat_eq; decide +kernel\n'
                     f'  rw [mask]\n  refine {proof} {mask}#64')
        lemma = 'scalar_' + self.where
        self.defs.append(f'\nprivate theorem {lemma} (v : Vector (BitVec 64) 31) :\n'
                         f'    {expr.replace("@.g","v")} =\n    {out.replace("@.g","v")} :=\n  {proof}')
        if use_vector and prev != 't':
            vec = atom(self.snapshot(prev))
            return out.replace('@.g', vec), ['vector_'+prev, lemma]
        val, steps = self.subst(out, prev)
        return val, [lemma] + steps

    def conditional(self, expr, prev):
        """Specialize compare_eq on a CCMP register or immediate encoding."""
        m = re.fullmatch(
            r'some \(((?:[\w.]+\.)?compareU) (true|false) (true|false) '
            r'(\(Conditional\.Ccmp(?:Imm|Reg)\.operands \(?⟨([\d, ]+)⟩\)?\)) '
            r'\(snapRegs \(site img \d+\) @\.g @\.sp \(@\.fl\.getD 0#4\)\)\)', expr)
        if not m:
            return None
        fn, imm, sub, fields, encoding = m.groups()
        sf, rm, code, rn, nzcv = [x.strip() for x in encoding.split(',')]
        width = 64 if sf == '1' else 32
        def operand(r):
            if r == '31':
                return f'0#{width}'
            return f'@.g[{r}]' if width == 64 else f'(@.g[{r}].setWidth 32)'
        a = operand(rn)
        b = f'{rm}#{width}' if imm == 'true' else operand(rm)
        rhs = f'if condHolds {code} fl then FlagValue.arithmetic {sub} {a} {b} else {nzcv}#4'
        name = 'ccmp_' + self.where
        self.defs.append(f'\nprivate theorem {name} (v : Vector (BitVec 64) 31) (pc sp : BitVec 64) (fl : BitVec 4) :\n'
                         f'    {fn} {imm} {sub} {fields} (snapRegs pc v sp fl) =\n'
                         f'    {rhs.replace("@.g", "v")} :=\n'
                         f'  CompareValue.compare_eq v pc sp {imm} {sub} {fields} fl')
        val, deps = self.subst('some (' + rhs.replace(' fl then', ' (@.fl.getD 0#4) then') + ')', prev)
        return val, [name] + deps

    def subst(self, expr, prev):
        """Substitute projections of one fixed input snapshot, marked with @."""
        deps, narrows = [], []
        def replace(m):
            k, narrow = m.groups()
            val = self.values[prev][k]
            if prev != 't':
                deps.append(fieldname(prev, k))
            if narrow and val.endswith('.setWidth 64'):
                receiver = val[:-len('.setWidth 64')]
                if atom(receiver) != receiver:  # e.g. x + y.setWidth 64
                    return before_dot(val) + narrow
                small = strip(receiver)
                # Use narrow32 only with evidence of word width. In
                # particular, a compound expression can be a halfword.
                # Sums, differences and the like of words alone are words.
                used = re.findall(r"(?<![\w.#'])[A-Za-z_]\w*", small)
                words = '.' not in small and '++' not in small and used and all(
                    self.inputs.get(i, '').endswith(' 32)') for i in used)
                if (words or
                        re.search(r'(?:#32|\.(?:setWidth|signExtend) 32)\b', small)
                        and not re.search(r"\.extractLsb'|\.(?:setWidth|signExtend) (?!32\b)", small)):
                    narrows.append(('narrow32', small))
                    return atom(small)
                if self.inputs.get(small, '').endswith(' 8)'):
                    narrows.append(('narrow8', small))
                    return small + '.setWidth 32'
            # FIELD consumes .setWidth 32, but other methods (rotateRight,
            # extractLsb', ...) remain just beyond the match.
            if narrow or expr.startswith('.', m.end()):
                return before_dot(val) + (narrow or '')
            return atom(val)
        if 'compareU ' in expr:
            reduced = self.conditional(expr, prev)
            if reduced:
                return reduced
        scalar = self.scalar(expr, prev)
        if scalar:
            return scalar
        load = re.fullmatch(r'IsaWitness.Forms.Impl.LdstKit.loadVal (\d+) (32|64) true \(Sail.BitVec.castWidth \((\w+)\)\)', expr)
        if load:
            _, w, d = load.groups()
            if w == '64':
                return d + '.signExtend 64', [f'Transfer.loadSX {d} rfl']
            return f'({d}.signExtend 32).setWidth 64', [f'Transfer.loadSW {d} rfl']
        out = FIELD.sub(replace, expr)
        if '@.g' in out:
            # A library operation takes the entire register vector.
            out = out.replace('@.g', atom(self.snapshot(prev)))
            if prev != 't':
                deps.append('vector_' + prev)
        check('@' not in out and not re.search(r'\bafter\d+\b', out), expr)
        steps = list(dict.fromkeys(deps)) + [r for r, _ in dict.fromkeys(narrows)]
        sel = re.search(r'condHolds (\d+) \(@\.fl.getD 0#4\)', expr)
        if sel:
            fl = self.values[prev]['fl']
            comp = comparison(fl, sel[1])
            if comp:
                test, lemma = comp
                out = out.replace(f'condHolds {sel[1]} ({atom(fl)}.getD 0#4)', f'decide ({test})')
                fact = f'select_{prev}_{sel[1]}'
                if fact not in self.used:
                    self.facts.append(f'  have {fact} : condHolds {sel[1]} {fl[5:]} = decide ({test}) := {lemma}')
                    self.used.add(fact)
                steps += ['Option.getD_some', fact]
        out = re.sub(r'^some \(\((some \(.*\))\).getD 0#4\)$', r'\1', out)
        return strip(out), steps

    def snapshot(self, i):
        """Build the vector on demand. Use a named predecessor once per update."""
        chain = []
        while i not in self.vectors:
            chain.append(i)
            i = self.raw[i][0]
        for i in reversed(chain):
            prev, raw = self.raw[i]
            before = self.vectors[prev]
            steps = [f'after{i}_g']
            if prev != 't':
                steps.append('vector_' + prev)
            rhs = raw.replace('@.g', atom(before))
            for k in ['sp', 'fl', 'V']:
                if '@.' + k in rhs:
                    rhs = rhs.replace('@.' + k, atom(self.values[prev][k]))
                    if prev != 't':
                        steps.append(fieldname(prev, k))
            app, _ = self.definition('regs' + i, 'Vector (BitVec 64) 31', rhs)
            self.vectors[i] = app
            self.recipes['vector_' + i] = (self.states[i]+'.g', app, steps, ' <;> rfl')
        return self.vectors[i]

    def instruction(self, prev, i, state, fields):
        self.where = 'after' + i
        check(set(fields) == {'g', 'sp', 'fl', 'V'}, 'missing Plain projection')
        src = 't' if prev == 't' else self.states[prev]
        fields = {k: re.sub(r'(?<!\w)' + re.escape(src) + r'\.', '@.', v.replace('('+src+').', src+'.'))
                  for k, v in fields.items()}
        known = set("g sp fl V setIfInBounds setWidth extractLsb' rotateRight getD "
                    "FlagValue arithmetic logical KitStp stpLE stpLEW patch fun j "
                    "none some true false if then else condHolds sshiftRight signExtend "
                    "mulVal by decide kernel Rd toNat get img site".split())
        # Untranslated operations are copied by Plain from the same
        # instruction in Paths. Accept that vocabulary, including ADRP,
        # without accepting arbitrary names introduced by a broken projection.
        path_row = re.search(rf'^def after{i} .*\n(.+)', self.paths, re.M)
        vocabulary = set(re.findall(r"[A-Za-z_][\w']*", path_row[1])) if path_row else set()
        for field, expr in fields.items():
            # A qualified name can also contain a typo. Check its components
            # against the source instruction just as for an unqualified name.
            list(arguments(expr))
            unknown = set(re.findall(r"[A-Za-z_][\w']*", expr)) - known - self.inputs.keys()
            check(not re.search(r'\bafter\d+\b', expr) and unknown <= vocabulary, f'unsupported {field} expression {expr}')
        self.raw[i] = prev, fields['g']
        # Read all four right-hand sides from prev, including stores with writeback.
        updates = writes(fields.pop('g'))
        check(all(int(j) < 31 for j in updates), 'invalid register destination')
        dest = DEST.search(self.raw[i][1])
        if dest:
            self.defs.append(f'\nprivate theorem dest{i} : {dest[1]} = {next(iter(updates))} := rfl')
            self.destinations[i] = [f'dest{i}']
        self.history.append((i, list(updates)))
        self.changed.update(updates)
        self.states[i] = state
        values = self.values[i] = {}
        for k in self.values[prev]:
            if k in fields:
                steps = [f'after{i}_{k}']
                expr = fields[k]
            else:
                j = k[2:-1]
                steps = [f'after{i}_g'] + self.destinations.get(i, [])
                expr = '@.' + k
                for a in reversed(updates):
                    if j == a:
                        steps.append(SELF)
                        expr = updates[a]
                        break
                    steps.append(NE)
            val, deps = self.subst(expr, prev)
            unfold = ' <;> rfl' if '.getD' in expr else ''
            if k == 'fl' and val.startswith('some (if '):
                self.helpers.add('ccmp')
            if k == 'V' and expr != '@.V':
                check(expr.startswith('patch @.V '), expr)
                val, _ = self.definition('mem' + i, 'Bytes', val)
                unfold = ' <;> rfl'
            elif k.startswith('g') and (re.search(r'\bsite img\b', val) or len(val) > 125 or (len(self.inputs) > 6 and ' ' in val)) and j in updates:
                val, _ = self.definition('value' + i + '_' + j, 'BitVec 64', val)
                unfold = ' <;> rfl'
            # Pass unchanged facts forward as proof terms on long paths.
            if len(self.inputs) > 6 and expr == '@.' + k and prev != 't':
                h = state.replace(' img ', ('_g' if k.startswith('g') else '_'+k) + ' img ')
                old = fieldname(prev, k)
                if k in fields:
                    self.terms[fieldname(i, k)] = f'{h}.trans {old}'
                elif len(updates) <= 1 and not dest:
                    self.helpers.add('keepAt')
                    lemma, ne = ('keepAt', ' (by decide)') if updates else ('sameAt','')
                    self.terms[fieldname(i, k)] = f'{lemma} (j := {j}) (by decide) {h}{ne} {old}'
            values[k] = val
            self.recipes[fieldname(i, k)] = (state + '.' + k, val, steps + deps, unfold)

    def registers(self, last):
        dst = sorted(self.changed, key=int)
        v = self.values[last]
        rhs = 't.g'
        for j in reversed(dst):
            rhs = f'{atom(rhs)}.setIfInBounds {j} ({v[reg(j)]})'
        app, decl = self.definition('regs', 'Vector (BitVec 64) 31', rhs)
        other = ''.join(f' (h{j} : j ≠ {j})' for j in dst)
        skip = lambda j: f'Vector.getElem_setIfInBounds_ne _ (by first | exact h{j} | exact Ne.symm h{j})'
        self.defs.append(f'\ntheorem regs_other {decl} (j : Nat) (hj : j < 31){other} :\n'
                         f'    ({app})[j] = t.g[j] := by\n  ' + rw(['regs'] + [skip(j) for j in dst]))
        for n, j in enumerate(dst):
            self.defs.append(f'\ntheorem regs_{j} {decl} : ({app})[{j}] = {v[reg(j)]} := by\n  '
                             + rw(['regs'] + [NE]*n + [SELF]))
        g = [f'  have gFinal : {self.states[last]}.g = {app} := by']
        if dst:
            g.append('    apply Vector.ext; intro j hj')
            for j in dst:
                fact = fieldname(last, reg(j))
                self.need(fact)
                g.extend([f'    by_cases h{j} : j = {j}', f'    · subst j; rw [{fact}, regs_{j}]'])
            args = ''.join(' h' + j for j in dst)
            rs = [f'regs_other {app[5:]} j hj{args}']
        else:
            rs = ['regs']
        for i, writes_i in reversed(self.history):
            rs.append(f'after{i}_g')
            rs.extend(self.destinations.get(i, []))
            rs.extend(skip(j) for j in reversed(writes_i))
        g.append('    ' + rw(rs))
        return app, g

    def premise(self, name, ty):
        self.where = name
        rs = []
        def state(m):
            return self.ids[m[0]]
        ty = re.sub(r'\(after\d+ img t[^)]*\)|\bt\b', state, ty)
        ty = re.sub(r'\((@\w+)\)\.', r'\1.', ty)
        def base(m):
            i, j = m.groups()
            k = 'sp' if j == '31' else reg(j)
            src = self.states[i] or 't'
            val = self.values[i][k]
            f = f'base{i}_{j}'
            if f not in self.used:
                pf = 'rfl' if i == 't' else fieldname(i, k)
                self.need(pf)
                self.facts.append(f'  have {f} : baseOf {src}.g {src}.sp {j} = {val} := {pf}')
                self.used.add(f)
            rs.append(f)
            return atom(val)
        def index(m):
            raw, j, opt, shift, i = m.groups()
            j = raw or j
            src = self.states[i] or 't'
            key = f'idx{i}_{j}_{opt or "x"}_{shift or 0}'
            val = '0#64' if j == '31' else self.values[i][reg(j)]
            f = fieldname(i, reg(j)) if i != 't' and j != '31' else 'rfl'
            steps = []
            if opt:
                steps += ['regOffsetG']
                if opt in ('3','7'):
                    steps += [f'CompareValue.lslX (s := {shift}) (by decide) _ {opt} (by decide)']
                elif opt == '6':
                    steps += [f'CompareValue.sxtw (s := {shift}) (by decide)']
                    val = f'({before_dot(val)}.setWidth 32).signExtend 64'
                elif opt == '2':
                    self.helpers.add('uxtw')
                    steps += [f'uxtw (s := {shift}) (by decide)']
                    val = f'({before_dot(val)}.setWidth 32).setWidth 64'
                else:
                    return m[0]  # Keep this operand with a named vector below.
                if shift != '0':
                    val = f'{atom(val)} <<< {shift}'
                else:
                    steps.append('BitVec.shiftLeft_zero')
            if key not in self.used:
                self.need(f)
                if j != '31':
                    steps.append(f'(WordResult.read64 {src}.g {j} (by decide)).trans {f}')
                lhs = m[0].replace('@'+i+'.g', src+'.g')
                proof = (rw(steps) + ' <;> ' if steps else '') + 'rfl'
                self.facts.append(f'  have {key} : {lhs} = {val} := by {proof}')
                self.used.add(key)
            rs.append(key)
            return atom(val)

        def vector(m):
            i = m[1]
            vec = self.snapshot(i)
            if i != 't':
                fact = 'vector_' + i
                self.need(fact)
                if fact not in rs:
                    rs.append(fact)
            return atom(vec)

        def projection(m):
            i, k = m.groups()
            if i != 't':
                f = fieldname(i, k)
                self.need(f)
                rs.append(f)
            return atom(self.values[i][k])
        if name.startswith(('link', 'user')):
            ty = re.sub(r'@(\w+)\.(g\[30\]|sp)', projection, ty)
            check('@' not in ty, ty)
            proof = (rw(rs) + '; ' if rs else '') + 'refine ' + name
        elif name.startswith('guard'):
            reduced = self.guard(name, ty)
            if reduced is None:
                # Preserve other predicates on the incoming flags or registers.
                ty = re.sub(r'@(\w+)\.(V|sp|fl)', projection, ty)
                ty = re.sub(r'@(\w+)\.g\b', vector, ty)
                check('@' not in ty and not re.search(r'\bafter\d+\b', ty), ty)
                proof = (rw(list(dict.fromkeys(rs))) + '; ' if rs else '') + 'refine ' + name
            else:
                ty, proof = reduced
        else:
            ty = re.sub(r'baseOf @(\w+)\.g @\1\.sp (\d+)', base, ty)
            ty = re.sub(r'(?:(?:IsaWitness.Release.Export.)?KitL1.rd64G (\d+)|regOffsetG (\d+) (\d+) (\d+)) @(\w+)\.g', index, ty)
            ty = re.sub(r'@(\w+)\.(V|sp)', projection, ty)
            # Untranslated library indices such as rdNG take a whole vector.
            ty = re.sub(r'@(\w+)\.g\b', vector, ty)
            offset = re.search(r'LoadStore\.StpPre\.offset ⟨1, (\d+), [^⟩]+⟩', ty)
            if offset:
                imm = int(offset[1])
                check(imm < 128, 'invalid STP imm7: ' + offset[1])
                n = 8 * (imm if imm < 64 else imm - 128)
                delta = f'delta{-n}' if n < 0 else f'deltaPlus{n}'
                if delta not in self.used:
                    self.facts.append(f'  have {delta} : {offset[0]} = {n}#64 := by decide +kernel')
                    self.used.add(delta)
                rs.append(delta)
                if n < 0:
                    ty = ty.replace('+ ' + offset[0], f'- {-n}#64')
                    rs.append('← BitVec.sub_eq_add_neg')
                else:
                    ty = ty.replace(offset[0], f'{n}#64')
            if ' + BitVec.ofInt 64 (0)' in ty:
                ty = ty.replace(' + BitVec.ofInt 64 (0)', '')
                rs.extend(['zeroOff', 'BitVec.add_zero'])
            ty = re.sub(r'BitVec.ofInt 64 \((\d+)\)', r'\1#64', ty)
            ty = ty.replace('IsaWitness.Release.Export.SvebM1b.', 'SvebM1b.')
            for _ in range(2):
                ty = re.sub(r'\(([\w.\[\]]+)\)', r'\1', ty)
            ty = re.sub(r'\(\(([^()]+|\([^()]+\) \+ \d+#64)\)\)', r'(\1)', ty)
            check('@' not in ty and ty.startswith(('SpanAt ', 'ReadOK ', 'WriteNormalOK ', 'stackOK ')), ty)
            name = self.premises.get(ty, name)
            proof = (rw(rs) + '; ' if rs else '') + 'refine ' + name
        if ty in self.premises:
            # A duplicated guard needs the same binder in its proof as well.
            proof = re.sub(r'\b' + re.escape(name) + r'\b', self.premises[ty], proof)
            name = self.premises[ty]
        self.premises[ty] = name
        self.obligations.append('  · ' + proof)

    def guard(self, name, ty):
        truth = ty.endswith('= true')
        pf = f'(decide_eq_true {name})' if truth else f'(decide_eq_false {name})'
        m = re.fullmatch(r'\(?(!?)(cbz|tbz)IsZero ([01]) (?:(\d+) )?(\d+) @(\w+)\.g\)? = (true|false)', ty)
        if m:
            neg, op, wide, bit, j, i, _ = m.groups()
            if j == '31':
                return None
            src = self.states[i] or 't'
            width = 'X' if wide == '1' else 'W'
            val = self.values[i][reg(j)]
            f = fieldname(i, reg(j)) if i != 't' else 'rfl'
            self.need(f)
            if width == 'W':
                val = before_dot(val) + '.setWidth 32'
            if op == 'cbz':
                eq = '=' if truth != bool(neg) else '≠'
                lemma = ('cbnz' if neg else 'cbz') + width
                if neg and not truth:
                    pf = f'(decide_eq_false (not_not_intro {name}))'
                return f'{val} {eq} 0#{64 if wide=="1" else 32}', f'refine (CompareValue.{lemma} {src}.g {j} (by decide) {f}).trans {pf}'
            k = int(bit) + 32*int(wide)
            test = f'{before_dot(val)}.getLsbD {k} = {str(truth == bool(neg)).lower()}'
            read = f'Exit.bit{width} {src}.g {bit} {j} (by decide)'
            fact = f'bit{i}_{j}_{k}'
            if fact not in self.used:
                bn = 'x' if width == 'X' else '(x.setWidth 32)'
                self.facts.append(f'  have {fact} : tbzIsZero {wide} {bit} {j} {src}.g = !{before_dot(val)}.getLsbD {k} :=\n'
                                  f'    ({read}).trans (congrArg (fun x : BitVec 64 => !{bn}.getLsbD {k}) {f})')
                self.used.add(fact)
            if neg:
                return test, f'rw [{fact}, Bool.not_not]; refine {name}'
            return test, f'rw [{fact}, {name}]; rfl'
        m = re.fullmatch(r'∃ fl, @(\w+)\.fl = some fl ∧ condHolds (\d+) fl = (true|false)', ty)
        if not m:
            return None
        i, cc, _ = m.groups()
        if i == 't':
            return ty.replace('@t.', 't.'), 'apply ' + name
        f = fieldname(i, 'fl')
        self.need(f)
        flags = self.values[i]['fl']
        comp = comparison(flags, cc)
        if not comp:
            return ty.replace('@'+i+'.fl', flags), f'rw [{f}]; apply {name}'
        test, lemma = comp
        if not truth:
            # Use the complementary template. Replacing an operator
            # in the rendered text would also edit nested selects.
            if (cc in ('0', '1') and lemma.startswith('CompareValue.')) or lemma.startswith('CompareValue.sub_hi '):
                test = comparison(flags, str(int(cc) ^ 1))[0]
                if cc == '1':
                    pf = f'(decide_eq_false (not_not_intro {name}))'
                elif cc == '8':
                    pf = f'(decide_eq_false (BitVec.not_lt.mpr {name}))'
            else:
                test = f'¬ ({test})'
        return test, (f'rw [{f}]; refine ⟨_, rfl, ?_⟩\n    '
                      f'refine ({lemma}).trans {pf}')

    def signing_conditions(self, conditions, proof, rows):
        """Check the signed header before identical premises can be merged."""
        types = dict(conditions)
        names = [name for name, _ in conditions]
        # Check the names before reducing. A proof can also have local flagsN,
        # which are not arguments. Flags supplied by the caller remain unsupported.
        check(not any(n.startswith('flags') for n in names), 'body requires incoming flags')
        # The generated proof uses each condition by name, sometimes more than once.
        used = set(re.findall(r'\b(?:link|user|span|stack|perm|guard)\d+\b', proof))
        check(len(types) == len(names) and set(names) == used,
              f'signed body conditions differ from proof: expected {sorted(used)}, got {names}')
        operations = dict(re.findall(r'obtain ⟨v(\d+),.* := Recorded\.(paciasp|autiasp)At ', proof))
        links = [a for a in self.inputs if a.startswith('lr')]
        check(links == ['lr' + i for i in operations], f'expected links for {operations}, got {links}')
        expected = []
        for (i, _), fields in rows.items():
            lr = 'lr' + i
            if i in operations:
                check(self.inputs[lr] == f'({lr} : BitVec 64)', 'expected a 64-bit link: ' + lr)
                pre = self.states[self.raw[i][0]] or 't'
                link, user = 'link' + i, 'user' + i
                # PACIASP produces the signed word. AUTIASP consumes it.
                if operations[i] == 'paciasp':
                    signed, plain = lr, f'({pre}.g[30])'
                else:
                    signed, plain = f'{pre}.g[30]', lr
                check(types.get(link) == f'{signed} = Pac.linkAt s {plain} {pre}.sp',
                      f'expected {link} relating lr{i} and x30 at the previous stack pointer')
                check(types.get(user) == f'∀ i, Pac.topBit s ≤ i → {plain}.getLsbD i = false',
                      f'expected {user} bounding the unsigned address {plain}')
                expected.extend([link, user])
            else:
                # Pair accesses put stack before perm, single accesses after it.
                pair = 'lo' + i in self.inputs or 'KitStp.' in fields['V']
                memory = ('span', 'stack', 'perm') if pair else ('span', 'perm', 'stack')
                expected.extend(n + i for n in ('guard', *memory) if n + i in used)
        check(names == expected, f'signed body conditions out of order: expected {expected}, got {names}')

    def generate(self):
        header = re.search(r'^theorem body (.*?) := by$', self.paths, re.M | re.S)
        check(header, 'missing theorem body or its proof')
        args, sep, result = header[1].partition(' :\n    ')
        check(sep, 'missing contract after body arguments')
        contract, _, states = result.partition('\n      ')
        check(re.fullmatch(r'RecordedContractN plan E P \d+ \(site img \d+\) \(site img \d+\)', contract),
              'unrecognized body contract: ' + contract)
        lines = args.splitlines()
        sign = '(sign : Pac.Signing (seeReset s).regs) '
        keyed = sign in args
        prefix = '    (s : State) (P : BitVec 64 → Prop) ' + (sign if keyed else '') + '(t : StateSnap)'
        check(lines[:2] == ['{img : Image} {plan : AccessPlan} {E : Env}',
                           '    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)'],
              'unrecognized body parameters: ' + ' '.join(lines[:2]))
        check(len(lines) >= 3 and lines[2].startswith(prefix),
              'unrecognized body state or signing arguments: ' + str(lines[2:3]))
        values = lines[2][len(prefix):]
        self.inputs = {a: f'({a} : BitVec {w})' for a, w in re.findall(r'\((\w+) : BitVec (\d+)\)', values)}
        check(values == ''.join(' ' + v for v in self.inputs.values()), 'unexpected body values: ' + values)
        out = '(out img t' + ''.join(' ' + a for a in self.inputs) + ')'
        relation = ('(fun u => atSnap s t u ∧ Pac.SameKey s u) (fun v => atSnap s {} v ∧ Pac.SameKey s v)'
                    if keyed else '(atSnap s t) (atSnap s {})')
        check(states == relation.format(out), 'expected atSnap on both sides ' +
              ('with' if keyed else 'without') + ' Pac.SameKey, got ' + states)
        # Check the sequence before grouping. Grouping alone hides swapped
        # equations within one instruction, or a missing theorem header.
        order = re.findall(r'^def after(\d+) ', self.paths, re.M)
        rows = {}
        projections = [x for x in self.plain.splitlines() if x.strip()]
        pos = 0
        for i in order:
            self.where = 'after' + i
            for k in ('g', 'sp', 'fl', 'V'):
                label = f'after{i}_{k}'
                chunk = projections[pos:pos+4]
                check(chunk and chunk[0].startswith('theorem '+label+' '),
                      'missing or out-of-order Plain header ' + label)
                check(len(chunk) >= 2 and chunk[1].startswith('    (after'),
                      'missing Plain equation ' + label)
                eq = re.fullmatch(r'    (\(after(\d+) img t[^)]*\))\.(\w+) = (.+) := by', chunk[1])
                check(eq, 'malformed Plain equation ' + label)
                check((eq[2], eq[3]) == (i, k), 'Plain equation out of order at ' + label)
                check(len(chunk) == 4 and chunk[2] == '  delta after'+i and
                      (chunk[3] == '  with_reducible rfl' or
                       re.fullmatch(r'  rw \[plain\d+ .+\]', chunk[3])),
                      'missing or malformed Plain proof ' + label)
                rows.setdefault((i, eq[1]), {})[k] = eq[4]
                pos += 4
            # Branch explanations accompany the projections. The step uses
            # the original guard from body and proves its own reduction.
            if pos < len(projections) and projections[pos].startswith(f'theorem guard{i}_iff '):
                check(pos+2 < len(projections) and projections[pos+1].endswith(' ↔') and
                      ' := ' in projections[pos+2], 'malformed Plain guard')
                pos += 3
        check(pos == len(projections), 'unexpected Plain projection')
        check(len(rows) == len(order), 'inconsistent Plain state arguments')
        check(contract.split()[4] == str(len(order)), 'instruction count differs from body')
        last = 't'
        for (i, st), fields in rows.items():
            self.instruction(last, i, st, fields)
            last = i
        check(last != 't' and self.states[last] == out.replace('(out ', f'(after{last} '), 'out mismatch')
        self.ids = {st or 't': '@' + i for i, st in self.states.items()}
        self.where = 'body'
        conditions = [match(r'    \((\w+) : (.*)\)', line) for line in lines[3:]]
        if keyed:
            self.signing_conditions(conditions, self.paths[header.end():], rows)
        else:
            check(not any(a.startswith('lr') for a in self.inputs) and
                  not any(n.startswith(('link', 'user')) for n, _ in conditions),
                  'link or user without Pac.Signing')
        for name, ty in conditions:
            self.premise(name, ty)
        regs, g = self.registers(last)
        for k in ['sp', 'fl', 'V']:
            self.need(fieldname(last, k))
        final = '⟨' + ', '.join([regs] + [self.values[last][k] for k in ['sp', 'fl', 'V']]) + '⟩'
        head = '\n'.join(lines[:3] + [f'    ({n} : {ty})' for ty, n in self.premises.items()])
        body = ' '.join(['body l good det s P', 'sign t' if keyed else 't', *self.inputs] + ['?_']*len(self.obligations))
        return '\n'.join(self.defs + [
            f'\ntheorem step {head} :\n    {contract} {relation.format(final)} := by',
            *self.facts, *g,
            f'  have result : {out} = {final} := by',
            f'    delta out; apply snapEq gFinal sp_{last} fl_{last} V_{last}',
            f'  refine (congrArg (fun x => {contract} {relation.format("x")}) result).mp ?_',
            f'  refine {body}', *self.obligations, 'end ' + self.name])


def build(fn, folder):
    """The text of Steps.lean (None if no path has a step), how many paths have one, how many there are, and whether anything failed."""
    issues = {}
    own = {f'OpenDoor.{fn}', f'Steps.{fn}', f'OpenDoor.{fn}.Steps.{fn}'}
    def sections(module):
        text = (folder / (module + '.lean')).read_text()
        # Inspect every namespace line. Missing the same header in both
        # files would otherwise look like a successful, shorter path list.
        starts = []
        for line in re.finditer(r'^[ \t]*namespace\b.*$', text, re.M):
            header = line[0].split('--', 1)[0].split()
            check(len(header) == 2, f'{module}: unsupported namespace: {line[0]}')
            name = header[1]
            if re.fullmatch(r'path\d+', name):
                starts.append((line, name))
            else:
                # The function itself may be called path1.
                check(name in own or
                      re.fullmatch(r'(?:OpenDoor|Steps|after\d+|vector\d+|single\d+)(?:\.\w+)*', name)
                      and not re.search(r'\.path\d+$', name),
                      f'{module}: unsupported namespace: {line[0]}')
        found = {}
        for pos, (start, name) in enumerate(starts):
            stop = starts[pos+1][0].start() if pos+1 < len(starts) else len(text)
            body = text[start.end()+1:stop]
            end = re.search(r'^[ \t]*end[ \t]+'+name+r'[ \t]*(?:--.*)?$', body, re.M)
            if name in found or not end:
                issues[name] = module + ': duplicate or incomplete path namespace'
            found[name] = body[:end.start()] if end else ''
        return found
    paths, plain = sections('Paths'), sections('Plain')
    check(paths, 'missing paths')
    result = [HEADER.replace('FN', fn)]
    failed = False
    completed = 0
    helpers = set()
    for name in plain.keys() - paths.keys():
        print(fn, name, 'body skipped: Plain path absent from Paths')
        failed = True
    for name, p in paths.items():
        if name in issues:
            print(fn, name, 'body skipped:', issues[name])
            failed = True
            continue
        proof = PathProof(name, p, plain.get(name, ''))
        try:
            result.append(proof.generate())
            completed += 1
            helpers.update(proof.helpers)
            print(fn, name, 'generated')
        except (ValueError, AttributeError, IndexError, KeyError, RecursionError) as e:
            print(fn, name, proof.where, 'skipped:', e)
            failed = True
    result[1:1] = ['\n'+v for k,v in HELPERS.items() if k in helpers]
    result.append(f'end OpenDoor.{fn}.Steps.{fn}\nend\n')
    return '\n'.join(result) if completed else None, completed, len(paths), failed


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--function', required=True)
    parser.add_argument('--out', type=Path, required=True, help='the folder above OpenDoor; if the new Steps.lean is another one, the old one becomes Steps.lean.old')
    args = parser.parse_args(argv)
    fn = args.function
    check(re.fullmatch(r'\w+', fn), f'{fn}: only names of letters, digits and _ are taken')
    folder = args.out / 'OpenDoor' / fn
    dest = folder / 'Steps.lean'
    text = None
    kept = ''
    try:
        text, completed, total, failed = build(fn, folder)
    finally:
        # After a failure no old file may stand there. But it may have been changed by hand, so it is kept beside.
        # The same text again changes nothing: a second run must not touch what the first one kept.
        same = text is not None and dest.exists() and dest.read_text() == text
        if dest.exists() and not same:
            dest.replace(dest.with_name('Steps.lean.old'))
            kept = ' The earlier file is now Steps.lean.old.'
    if text is not None and not same:
        dest.write_text(text)
    print(f'{fn}: {completed} of {total} paths have a step.' + (' Steps.lean is not written.' if text is None else '')
          + (' Steps.lean was already the same.' if same else '') + kept)
    raise SystemExit(3 if failed else 0)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError) as e:
        raise SystemExit(str(e)) from None
