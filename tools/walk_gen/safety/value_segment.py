# SPDX-License-Identifier: Apache-2.0
"""Proofs of the register interpretation at each selected path boundary."""
from textwrap import indent

from . import array_fold, flag_value, loop_memory, scalar
from .compose import Gap
from .transfer import writes
from .value_trace import SIGNED_FORM, SIGNED_LT, signed
from .value_visit import product


def update(i, row, prev, nxt):
    g = f"{prev}.g"
    regs = {j: f"{g}[{j}]" for j in range(31)}
    if (row.tag == "subsShift" and row.fields[-1] != 31) or row.tag in ("csel", "csinc"):
        value, proof = scalar.operation(i, row, g, regs, flags=f"({prev}.fl.getD 0#4)",
                                        sp=f"{prev}.sp")
        r = row.fields[-1]
        return f"""have eq{i} : {nxt}.g = {g}.setIfInBounds {r} ({value}) :=
  congrArg (fun z => {g}.setIfInBounds {r} z) ({proof})"""
    return array_fold._update(row, i, prev, nxt, f"d{i}")


def compare(i, row, prev, nxt):
    g = f"{prev}.g"
    # Proving a change of representation after substituting a full snapshot
    # can normalize every earlier load. Prove it once on arbitrary GPRs.
    if row.tag == "subsImm":
        expr, proof = flag_value.nzcv(i, row, "baseRegs", {j: f"baseRegs[{j}]" for j in range(31)},
                                      flags=None, sp="stack")
        return f"""have fl{i} : {nxt}.fl.getD 0#4 = {expr.replace('baseRegs', g)} := by
  have project (baseRegs : Vector (BitVec 64) 31) (stack : BitVec 64) := {proof}
  exact project {g} {prev}.sp"""
    expr, proof = flag_value.nzcv(i, row, "baseRegs",
                                  {j: f"baseRegs[{j}]" for j in range(31)}, flags=None)
    return f"""have fl{i} : {nxt}.fl.getD 0#4 = {expr.replace('baseRegs', g)} := by
  have project (baseRegs : Vector (BitVec 64) 31) := {proof}
  exact project {g}"""


def finish(names, loads, order=False):
    # First project the written register, then expand only the selected arm.
    facts = ", ".join([*names, *loads, "BitVec.toNat_ofNat", "BitVec.toNat_add",
                       "BitVec.toNat_sub", "BitVec.toNat_ushiftRight", "Nat.shiftRight_eq_div_pow"])
    # A selected arm can depend on a signed test, which omega reads after a split.
    signs = f" <;> (try simp only [{SIGNED_FORM}] at *)" if order else ""
    return f"(repeat' split) <;> (try simp [{facts}]){signs} <;> omega"


def comparison(bits, code, g, fl, source, test, simp, tail):
    if code not in (0, 1, 2, 3, 8, 9, 10, 11, 12, 13):
        raise ValueError("unsupported register comparison")
    invert = code in (1, 2, 9, 10, 13)
    result = f"decide {test}"
    if invert:
        result = f"!decide {test}"
    if code >= 10 or code < 2:
        # Each operand is the register interpretation at the comparison.
        rule = {0: "eq", 1: "ne", 10: "ge", 11: "lt", 12: "gt", 13: "le"}[code]
        return f"""have pred{g} : condHolds {code}#4 ({fl}.fl.getD 0#4) = ({result}) := by
  change condHolds {code}#4 ({source[1]}.fl.getD 0#4) = _
  rw [fl{source[0]}]
  refine CertiFFI.Card.Entry.CallSafety.ValueSigned.{rule} ({'.inr' if bits == 64 else '.inl'} rfl) ?_ ?_ <;>
    (simp [{simp}, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.toNat_add, BitVec.toNat_sub,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;>
      {tail})"""
    lemma = ("hs" if code < 8 else "hi") + str(bits)
    return f"""have pred{g} : condHolds {code}#4 ({fl}.fl.getD 0#4) = ({result}) := by
  change condHolds {code}#4 ({source[1]}.fl.getD 0#4) = _
  rw [fl{source[0]}]
  have inv3 (f : BitVec 4) : condHolds 3#4 f = !condHolds 2#4 f := by rfl
  simp only [inv3, FlagValue.ls, FlagValue.{lemma}, BitVec.lt_def]
  apply Bool.eq_iff_iff.mpr
  simp [{simp}, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;>
    {tail}"""


def segment(si, s):
    em = si.em
    p, abi = em.program, em.abi
    sk = p.skeleton
    path = p.paths[s.index]
    body = path.kind in ("back", "exit")
    ns = f"path{s.index}"
    header = " ".join(si.values)
    params = f" ({header} : Nat) (hb : bound {si.args} {si.state})" if body else ""
    pre = f"(Head s {si.args} {si.state})" if body else "(atSnap s (initial s))"
    left = f"(site img {sk.head if body else 0})"
    guards = {t.word: t for t in s.tests}
    order = signed(em.plan)
    for test in s.tests:
        params += f" (g{test.word} : {'' if test.taken else '¬'}{em.term(test.predicate)})"
    if path.returns:
        post = f"(Done s {em.term(s.get(abi.result))})"
        contract = "Loop.ReturnedN"
    else:
        values = product(em.term(s.get(r)) for r in sk.carried)
        post = f"(Head s {si.args} {values})"
        contract = "RecordedContractN"
        left += f" (site img {sk.head})"
    args, names, lines = [], ["origin"], []
    if body:
        facts = [f"reg{r}" for r in sk.carried + sk.stable]
        lines += [f"rintro u start ⟨g,snap,kept,{','.join(facts)}⟩",
                  "let t : StateSnap := { initial s with g := g }",
                  "have origin : t.g = g := rfl",
                  # omega reads a single carried value at type Nat, not at the abbreviation.
                  "simp only [bound, Values] at hb"]
        names.extend(facts)
    else:
        lines += ["intro u start snap", "let t := initial s", "have origin : t.g = s.regs.gpr := rfl"]
        names.extend(x for x in si.grants if x != "inp")
    if si.array:
        lines += ["have small := inp.low"]
        if not body:
            names.append("inp.len")
    for test in s.tests:
        if test.predicate.op == SIGNED_LT:
            # The linear form of a signed decision, for index and range arithmetic.
            lines += [f"have order{test.word} := g{test.word}",
                      f"simp only [{SIGNED_FORM}] at order{test.word}"]
    prev = "t"
    written = set()
    data = {i: x for i, _, x in s.writes}
    flags = None
    for i in path.words[:path.before_ret]:
        row = p.rows[i]
        tag, f = row.tag, row.fields
        simp = ", ".join(names)
        if tag == "ldrReg":
            ix = em.term(data[i].args[1])
            size = 4 << f[0]
            shift = size.bit_length()-1
            addr = loop_memory.effective(row, prev)
            g = f"{prev}.g"
            lines += [f"""have inside{i} : {ix} < a0.length := by omega
let d{i} := a0[{ix}]?.getD 0
have loc{i} : {addr} = addr {si.ptr} {ix} := by
  have offset : regOffsetG {f[1]} 3 {shift} {g} = {g}[{f[1]}] <<< ({shift} : Nat) :=
    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx
      {f[1]} {shift} (by decide) (IsaWitness.Release.Export.KitL1.onGpr {g})
  have idx : {g}[{f[1]}].toNat = {ix} := by
    simp [{simp}, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub,
      Nat.shiftRight_eq_div_pow] <;> omega
  have ptr : {g}[{f[4]}] = {si.ptr} := by simp [{simp}]
  rw [offset]
  change {g}[{f[4]}] + _ = _
  rw [ptr, addr]
  apply congrArg (fun x : BitVec 64 => {si.ptr} + x)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, idx, BitVec.toNat_ofNat, Nat.mul_comm {ix}] <;> rfl
have span{i} : SpanAt {si.scope} ({addr}) {size} {size} := by
  rw [loc{i}]
  exact inp.span inside{i}
have perm{i} : ReadOK s {prev}.V ({addr}) {size} d{i} := by
  rw [loc{i}]
  change ReadOK s (initial s).V (addr {si.ptr} {ix}) {size} d{i}
  simpa [d{i}, List.getElem?_eq_getElem inside{i}] using inp.read {ix} inside{i}"""]
            args.append(f"d{i}")

        suffix = "".join(" "+a for a in args)
        # Keep the recorded snapshot opaque during instruction reduction.
        nxt = f"z{i}"
        lines.append(f"let {nxt} := {ns}.after{i} img t{suffix}")
        if tag in ("subsShift", "subsImm"):
            lines.append(compare(i, row, prev, nxt))
            flags = (i, nxt)
        if tag in ("csinc", "csel", "condBranch"):
            cond = f[2] if tag != "condBranch" else f[1]
            pred = data[i].args[0] if tag != "condBranch" else guards[i].predicate
            lines.append(comparison(32 << p.rows[flags[0]].fields[0], cond, i, prev,
                                    flags, em.term(pred), simp, finish(names, args, order)))
            if tag != "condBranch":
                names.append(f"pred{i}")
                if "FlagValue.selectX" not in names:
                    names.append("FlagValue.selectX")
        if i in guards:
            test = guards[i]
            taken = str(dict(path.edges)[i] == row.targets[0]).lower()
            if tag == "condBranch":
                lines.append(f"""have guard{i} : ∃ fl, {prev}.fl = some fl ∧ condHolds {f[1]}#4 fl = {taken} := by
  refine ⟨{prev}.fl.getD 0#4, rfl, ?_⟩
  rw [pred{i}, decide_eq_{str(test.taken).lower()} g{i}] <;> rfl""")
            else:
                x = em.term(test.predicate.args[0])
                neg = "!" if tag == "cbnz" else ""
                if test.bits != 64:
                    raise Gap(i, tag, "projection", "narrow zero test")
                close = f"simp [g{i}]"
                if args:
                    # simp would rewrite the default 0 of a loaded element, and g{i} would no longer match.
                    fact = "beq_iff_eq.mpr" if test.taken else "beq_eq_false_iff_ne.mpr"
                    close = f"rw [{fact} g{i}] <;> rfl"
                facts = ", ".join([*names, *args])
                lines.append(f"""have guard{i} : ({neg}cbzIsZero 1#1 {f[-1]} {prev}.g) = {taken} := by
  have n : {prev}.g[{f[-1]}].toNat = {x} := by
    simp [{facts}, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> omega
  rw [Loop.zero64 _ {f[-1]} (by decide) n]
  {close}""")
        lines.append(update(i, row, prev, nxt))
        written.update(writes(row))
        names.append(f"eq{i}")
        prev = nxt
    actual = " ".join(p.arguments(path))
    keep = ", ".join(names + [f"show {r} ≠ j by omega" for r in sorted(written)])
    lines += [f"have saved : Same s {prev}.g := by", "  intro j hj high",
              f"  simpa [{keep}] using kept j hj high" if body else f"  simp [{keep}]"]
    simp = ", ".join(dict.fromkeys(names))
    regs = (abi.result,) if path.returns else sk.carried
    for r in regs:
        lines += [f"""have val{r} : {prev}.g[{r}].toNat = {em.term(s.get(r))} := by
  simp [{simp}, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;>
    {finish(names, args, order)}"""]
    if path.returns:
        lines += [f"""have emptyLog : Recorded plan E {si.scope} 0 u u :=
  ⟨SysRun.refl E u,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩
exact {ns}.finish l good det s {si.scope} t {actual}
  (Run.refl E u) emptyLog start snap low lr (saved 30 (by decide) (by decide))
  (fun _ h => ⟨{prev}.g,⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,saved,val{abi.result}⟩)"""]
    else:
        for r in sk.stable:
            fact = si.stable(r, prev+".g")
            proof = f"simp [{simp}]"
            if not body and si.array and fact.endswith("= BitVec.ofNat 64 a0.length"):
                # The caller's length is a fact about numbers. State it for the register itself.
                rest = ", ".join(x for x in dict.fromkeys(names) if x != "inp.len")
                proof = f"rw [← inp.len, BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> simp [{rest}]"
            elif not body and "a0.length" in fact:
                raise Gap(path.words[0], p.rows[path.words[0]].tag, "projection",
                          f"X{r} keeps a value computed from the length through the loop")
            lines.append(f"have val{r} : {fact} := by {proof}")
        vs = ",".join(f"val{r}" for r in sk.carried + sk.stable)
        lines += [f"""obtain ⟨v,run,stop,h,log⟩ := {ns}.body l good det s {si.scope} t {actual} u start snap
exact ⟨v,run,stop,⟨{prev}.g,⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,saved,{vs}⟩,log⟩"""]
    return f"""theorem segment{s.index} {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) {si.binders} {si.assumptions}
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret){params} :
    {contract} plan E {si.scope} {path.cost} {left} {pre} {post} := by
{indent(chr(10).join(lines), '  ')}
"""
