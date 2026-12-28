# SPDX-License-Identifier: Apache-2.0
"""Generate per-form Lean applications and closed checks for seal route transitions."""

from seal_route import emit, render_point

K = "(by decide +kernel)"
SF, RD, RN, RM, RA = (31, 1), (0, 5), (5, 5), (16, 5), (10, 5)
IMM = [SF, RD, RN, (10, 12), (22, 1)]
REL = [(29, 2), (5, 19), RD]
SHIFT = [SF, (22, 2), RM, (10, 6), RN, RD]
WIDE = [SF, (21, 2), (5, 16), RD]
MASK = [SF, (22, 1), (16, 6), (10, 6), RN, RD]
PAIR = [SF, (15, 7), RA, RN, RD]
UNSIGNED = [(30, 1), (10, 12), RN, RD]
UNSCALED = [(30, 1), (12, 9), RN, RD]
INDEXED = [(30, 1), RM, (13, 3), (12, 1), RN, RD]

# Each field layout follows its Lean constructor in order. The integer in
# REG is the number of closed encoding and operand side conditions.
REG = {
    "orr": ("orr", SHIFT, 3), "subImm": ("subGpr", IMM, 3), "addImm": ("addGpr", IMM, 3),
    "adrp": ("adrp", REL, 2), "movz": ("movz", WIDE, 3), "subsImm": ("subsImm", IMM, 2),
    "movn": ("movn", WIDE, 3), "addExtend": ("addExtend", [SF, RM, (13, 3), (10, 3), RN, RD], 5),
    "addShift": ("addShift", SHIFT, 3), "ubfm": ("ubfm", MASK, 5),
    "subsShift": ("subsShift", SHIFT, 3), "csel": ("csel", [SF, RM, (12, 4), RN, RD], 2),
    "and": ("andImm", MASK, 6), "ands": ("andsImm", MASK, 5),
    "adr": ("adr", REL, 2), "madd": ("madd", [SF, RM, RA, RN, RD], 2),
}
BRANCH = {
    "cbz": ("cbz", [SF, (5, 19), RD], "Compare"),
    "tbz": ("tbz", [SF, (19, 5), (5, 14), RD], "BitTest"),
    "cond": ("bcond", [(5, 19), (0, 4)], "Cond"), "b": ("jump", [], "B"),
    "cbnz": ("cbnz", [SF, (5, 19), RD], "Compare"),
}
READ = {
    "ldrU": ("ldr", UNSIGNED), "ldar": ("ldar", [(30, 1), RN, RD]),
    "ldrReg": ("ldrReg", INDEXED), "ldrUH": ("ldrh", UNSIGNED[1:]),
    "ldrUB": ("ldrb", UNSIGNED[1:]), "ldur": ("ldur", UNSCALED),
    "ldrRegH": ("ldrhReg", INDEXED[1:]),
}
WRITE = {
    "strU": ("strU", UNSIGNED), "sturB": ("sturb", UNSCALED[1:]),
    "strUB": ("strbU", UNSIGNED[1:]), "strUH": ("strhU", UNSIGNED[1:]),
    "stur": ("stur", UNSCALED),
}


def fields(word, layout):
    return "⟨" + ",".join(str((word >> j) % (1 << n)) for j, n in layout) + "⟩"


class Step:
    def __init__(self, h, successor, ref):
        self.h, self.next, self.ref = h, successor, ref
        self.i, self.w, self.op = h["i"], h["w"], h["form"]
        self.guards = []
        self.fl = "(.inr rfl)" if successor["flags"] is None else "(.inl rfl)"

    def guard(self, name, typ):
        self.guards.append((name, typ))

    def basic(self):
        i = self.i
        return f"""  have e : Ordinary L p{i} p{i+1} := ⟨edge,avoid{self.ref}.cont {K} {K},{K},rfl,avoid{self.ref}.keep {K}⟩
  apply Segment.one edge
  intro s h
"""

    def register(self):
        name, layout, count = REG[self.op]
        stack = self.op in ("addImm", "subImm") and self.w % 32 == 31
        if stack:
            name = name.replace("Gpr", "Sp")
        change = self.op in ("subsImm", "subsShift", "ands")
        finish = "stack" if stack else "regFlags" if change else "reg"
        flags = "(.inl " + K + ")" if change and self.next["flags"] is not None else self.fl
        actions = []
        if self.op == "orr":
            actions.append("unfold orrValue at r")
        if self.op in ("subImm", "addImm", "subsImm"):
            actions.extend(["unfold addSubImmU at r", "rw [h.op64] at r"])
        elif self.op in ("adrp", "adr"):
            actions.extend(["unfold addrRelU at r", "rw [h.userPC] at r"])
        else:
            if self.op == "csel":
                actions.extend(["unfold selectU at r", f"rw [h.holds (f := {self.h['flags']}#4) rfl] at r"])
            actions.append("rw [gprVec_projRegs,h.gpr] at r")
        proof = "\n  ".join(actions)
        return self.basic() + f"""  obtain ⟨t,_,_,r⟩ := {name} h.track.ready (h.guard e) {fields(self.w, layout)}
    {' '.join([K]*count)}
  {proof}
  exact ⟨t,r.cycle,h.{finish} e r {K} {K} {K} {flags} rfl rfl⟩
"""

    def branch(self):
        name, layout, target = BRANCH[self.op]
        x = fields(self.w, layout) if layout else f"{self.w % 2**26}#26"
        action = "rw [h.track.ready.atPC]"
        if self.op == "cond":
            action = f"""obtain ⟨n,z,c,v⟩ := h.flags {self.h['flags']}#4 rfl
  unfold Forms.Conditional.holds
  rw [n,z,c,v,h.track.ready.atPC]"""
        elif self.op != "b":
            action = """unfold Compare.operand Compare.gprValue
  rw [h.gpr,h.track.ready.atPC]"""
        return self.basic() + f"""  obtain ⟨t,_,_,r⟩ := {name} (x := {x}) h.track.ready
    ⟨{K},{K},e.nr,formAvoidsOkPL_append_left e.cont.av,h.bt e.clear,h.track.sep,
     by unfold {target}.target; rw [h.track.ready.atPC]; decide +kernel⟩
  refine ⟨t,r.cycle,h.advance e r.cycle ?_ (r.gpr.trans h.gpr) (r.sp.trans h.sp)
    (by intro f hf; cases hf) (h.vector rfl rfl r.vec) r.extra
    (.same (fun a _ => r.frame a)) (h.content.same (fun a _ => r.frame a))⟩
  rw [r.pc]
  unfold {target}.target
  {action}
  decide +kernel
"""

    def read(self):
        d, op = self.h, self.op
        a, n, value = f"{d['addr']}#64", d["n"], f"{d['data']}#{d['n']*8}"
        self.guard("read", f"Reads L m {a} {n} {value}")
        if not d["clear"]:
            if op != "ldrUH":
                raise ValueError("unsupported post-indirect load")
            return f"""  apply Segment.one edge
  intro s h
  have cp : ClearPage (IsaWitness.Std.Cycle.seeReset state) p{self.i}.pc :=
    codeClear {K} {K} {K}
  have cont : Continues p{self.i}.word := avoid{self.ref}.cont {K} {K}
  obtain ⟨t,_,_,r⟩ := ldrh h.track.ready {fields(self.w, UNSIGNED[1:])} {K} {K} {K} {value}
    (h.clearView cp cont {K} (a := {a})
      (by rw [h.base]; decide +kernel) {K} {K} read {K} {K})
  exact ⟨t,r.cycle,h.afterLoad edge cont (avoid{self.ref}.keep {K}) r {K} {K} rfl rfl rfl rfl⟩
"""
        if op in ("ldpPost", "ldpOff"):
            post = op == "ldpPost"
            name = "ldpPost" if post else "pairOff"
            lo, hi = f"{d['data'] % 2**64}#64", f"{d['data'] >> 64}#64"
            cf = ",".join([K]*(8 if post else 6))
            extra = "h.track.small," if post else ""
            view = "h.sp" if post else "h.base"
            sp = "by rw [r.sp,h.sp]; decide +kernel" if post else "r.sp.trans h.sp"
            fl = "by intro f hf; cases hf" if self.next["flags"] is None else "h.preserveFlags rfl r.flags"
            return self.basic() + f"""  obtain ⟨t,_,_,r⟩ := {name} (x := {fields(self.w, PAIR)}) (lo := {lo}) (hi := {hi}) h.track.ready
    ⟨{cf},e.nr,formAvoidsOkPL_append_left e.cont.av,h.bt e.clear,
     {extra}by rw [h.sp]; decide +kernel,
     by rw [{view}]; exact h.pairView read {K}⟩
  refine ⟨t,r.cycle,h.advance e r.cycle (by rw [r.pc,h.track.ready.atPC]; decide +kernel)
    (by rw [r.gpr,h.gpr]; decide +kernel) ({sp}) ({fl}) (h.vector rfl rfl r.vec) r.extra
    (.same r.frame) (h.content.same r.frame)⟩
"""
        name, layout = READ[op]
        indexed = op in ("ldrReg", "ldrRegH")
        args = [K]*(6 if indexed else 3)
        if op in ("ldar", "ldur"):
            args.append("(h.bt e.clear)")
        args.append(value)
        if indexed:
            args.append("(h.bt e.clear)")
        off = ",h.offset" if indexed else ""
        post = "r.toLoad" if indexed else "r"
        return self.basic() + f"""  obtain ⟨t,_,_,r⟩ := {name} h.track.ready {fields(self.w, layout)}
    {' '.join(args)}
    (h.loadView e (a := {a}) (by rw [h.base{off}]; decide +kernel)
      {K} {K} read {K} {K})
  exact ⟨t,r.cycle,h.load e {post} {K} {K} rfl {self.fl} rfl rfl⟩
"""

    def write(self):
        d, op = self.h, self.op
        a, n, value = f"{d['addr']}#64", d["n"], f"{d['data']}#{d['n']*8}"
        self.guard("wr", f"Writable L {a} {n}")
        pair = op in ("stpOff", "stpPre")
        x = fields(self.w, PAIR if pair else WRITE[op][1])
        code = self.basic()
        if op == "stpPre":
            code += f"""  have addr : pairAddr s {x} = {a} := by unfold pairAddr; rw [h.base]; decide +kernel
  obtain ⟨t,_,_,r⟩ := stpPre (x := {x}) h.track.ready
    ⟨{K},{K},{K},{K},{K},e.nr,formAvoidsOkPL_append_left e.cont.av,h.bt e.clear,
     h.track.small,h.track.sep,h.track.pages.alias _ _,by rw [h.sp]; decide +kernel,
     by rw [addr]; exact h.write wr,by rw [addr]; decide +kernel,by rw [addr]; decide +kernel⟩
"""
        else:
            target = "pairVa" if pair else "IsaWitness.Release.Export.KitStore.storeVAB"
            name = ("stpOffW" if n == 8 else "stpOff") if pair else WRITE[op][0]
            cf = " ".join([K]*(4 if pair else 2))
            guard, mapped = "writeGuard", K
            if pair and d["addr"] % n:
                name, guard, mapped = "stpOffHalf", "writeHalf", "mp"
                self.guard("mp", f"(List.range {n}).all (fun j => (L).mapped ({a} + BitVec.ofNat 64 j)) = true")
            code += f"""  obtain ⟨t,_,_,r⟩ := {name} h.track.ready {x} {cf}
    (h.{guard} e (a := {a}) (by unfold {target}; rw [h.base]; decide +kernel)
      {K} wr {mapped} {K} {K})
"""
        if pair:
            sp = "r.sp.trans (addr.trans (by decide +kernel))" if op == "stpPre" else "r.sp.trans h.sp"
            rw = "rw [addr] at fr hb" if op == "stpPre" else "unfold pairVa at fr hb; rw [h.base] at fr hb"
            return code + f"""  have fr := r.frame
  have hb := r.bytes
  {rw}
  unfold IsaWitness.Forms.Impl.LdstKit.storeData at hb
  rw [h.gpr] at hb
  exact ⟨t,r.cycle,h.storePair e (a := {a}) (n := {n}) (d := {value})
    r.cycle r.pc r.gpr ({sp}) r.vec r.extra fr hb {K} {K} {K} rfl rfl rfl rfl⟩
"""
        return code + f"""  unfold IsaWitness.Release.Export.KitStore.storeVAB IsaWitness.Forms.Impl.LdstKit.storeData at r
  rw [h.base,h.gpr] at r
  exact ⟨t,r.cycle,h.store e (a := {a}) (n := {n}) (d := {value}) r
    {K} {K} {K} rfl rfl {self.fl} rfl rfl⟩
"""

    def vector(self):
        d, w, op = self.h, self.w, self.op
        pair = [(30, 2), (15, 7), RA, RN, RD]
        if op in ("movi", "dup"):
            if op == "movi":
                name = "movi"
                form = [(30, 1), (29, 1), (18, 1), (17, 1), (16, 1), (13, 3), (12, 1)]
                form += [(j, 1) for j in range(9, 4, -1)] + [RD]
                x = f"⟨{fields(w, form)},by unfold IsaWitness.Forms.Impl.Forms.VectorLogical.Movi.avoidsBic; decide +kernel⟩"
                rewrite = ""
            else:
                name = "dupGeneral"
                x = fields(w, [(30, 1), (16, 5), RN, RD])
                val = f"((IsaWitness.Forms.Impl.Forms.VectorTransfer.DupGeneral.result {x} (onGpr s.regs.gpr)).setWidth 128)"
                rewrite = f"""  change VecPost s t {w%32} {w%32} {val} {val} at r
  rw [h.gpr] at r
"""
            return self.basic() + f"""  obtain ⟨t,_,_,r⟩ := {name} h.track.ready (h.guard e) h.simd {x} {K} {K} {K} rfl
{rewrite}  exact ⟨t,r.cycle,h.vecResult e r {K} rfl rfl {self.fl} {K if op == 'dup' else 'rfl'} rfl⟩
"""
        a, n, data = f"{d['addr']}#64", d["n"], d["data"]
        if op == "ldpQ":
            lo, hi = f"{data % 2**128}#128", f"{data >> 128}#128"
            self.guard("lo", f"Reads L m {a} 16 {lo}")
            self.guard("hi", f"Reads L m {d['addr']+16}#64 16 {hi}")
            return self.basic() + f"""  obtain ⟨t,_,_,r⟩ := ldpQ h.track.ready (h.guard e) {fields(w, pair)} {K} {K} {K} {K} {K} {lo} {hi}
    (by unfold QAddr; rw [h.base]; exact h.qView lo {K} {K})
    (by unfold QAddr; rw [h.base]; exact h.qView hi {K} {K})
    (fun a hit => ⟨(h.simd a hit).1,(h.simd a hit).2.2⟩)
  exact ⟨t,r.cycle,h.vecResult e r {K} rfl rfl {self.fl} {K} {K}⟩
"""
        self.guard("wr", f"Writable L {a} {n}")
        self.guard("mp", f"(List.range {n}).all (fun j => (L).mapped ({a} + BitVec.ofNat 64 j)) = true")
        name = {"stpQ": "stpVecOff", "sturQ": "sturVec", "strUQ": "strVecU"}[op]
        reg = w % 32
        code = self.basic()
        if op == "stpQ":
            if (w >> 10 & 31) != reg:
                raise ValueError("expected duplicate Q source in store pair")
            code += f"  let fields : IsaWitness.Forms.Impl.Forms.SimdFpPair.StpOffset.Fields := {fields(w, pair)}\n"
            x, enc, guard = "fields", "(by unfold fields; decide +kernel)", "vecPairWrite"
            rewrite = f"""  have low : IsaWitness.Forms.Impl.SimdReg.readV (IsaWitness.Forms.Impl.Forms.SimdFpPair.pairRegister fields.rt)
      IsaWitness.Forms.Impl.LdstKit.VectorPairSize.quad.transfer.bits s.regs = {d['vec'][reg]}#128 := value
  rw [low] at r"""
        else:
            x = fields(w, [(30, 2), (23, 1), (10, 12) if op == "strUQ" else (12, 9), RN, RD])
            enc, guard = K, "vecWrite"
            rewrite = f"""  change WritePost s t {a} {n} (IsaWitness.Forms.Impl.SimdReg.readV {reg} 128 s.regs) at r
  rw [value] at r"""
        return code + f"""  obtain ⟨t,_,_,r⟩ := {name} h.track.ready {x} {K} {enc} .quad rfl
    (h.{guard} e (a := {a}) (by unfold IsaWitness.Release.Export.KitStore.storeVAB; rw [h.base]; decide +kernel)
      {K} wr mp {K} {K}{' ' + K if op == 'stpQ' else ''})
    (fun a hit => (h.simd a hit).1)
  unfold IsaWitness.Release.Export.KitStore.storeVAB at r
  rw [h.base] at r
  have value : IsaWitness.Forms.Impl.SimdReg.readV {reg} 128 s.regs = {d['vec'][reg]}#128 :=
    h.vec.{1+reg} _ rfl
{rewrite}
  exact ⟨t,r.cycle,h.store e (a := {a}) (n := {n}) (d := {data}#{n*8}) r
    {K} {K} {K} rfl rfl {self.fl} rfl rfl⟩
"""

    def indirect(self):
        ret = self.op == "ret"
        x = self.w >> 5 & 31
        target = "" if ret else "unfold Indirect.target Compare.gprValue; "
        bt = f"fun _ => retClear h.track.ready g {K} r.cycle" if ret else "by intro v; cases v"
        return f"""  apply Segment.one edge
  intro s h
  have g : {self.op.capitalize()}Guard s p{self.i}.word ⟨{x}⟩ :=
    ⟨{K},{K},{K},avoid{self.ref}.indirect {K},h.bt rfl,h.track.sep,
     {'rfl,' if ret else ''}by {target}rw [h.gpr]; decide +kernel⟩
  obtain ⟨t,_,_,r⟩ := {self.op} h.track.ready g
  refine ⟨t,r.cycle,h.indirect edge (avoid{self.ref}.indirectKeep {K}) g.av r.cycle ?_ r.gpr r.sp r.vec r.extra r.frame
    ({bt}) rfl rfl rfl rfl rfl⟩
  rw [r.pc]
  {target}rw [h.gpr]
  decide +kernel
"""

    def proof(self):
        if self.op in REG:
            return self.register()
        if self.op in BRANCH:
            return self.branch()
        if self.op in ("br", "ret"):
            return self.indirect()
        if self.op == "mrs":
            return f"""  exact Segment.thread edge {self.w%32}#5 {K} {K} {K} {K} {K} rfl
    {K} {K} {K} rfl rfl rfl rfl
"""
        if self.op == "bl":
            return f"""  exact Segment.call ⟨edge,avoid{self.ref}.cont {K} {K},{K},rfl,avoid{self.ref}.keep {K}⟩ {self.w%2**26}#26
    {K} {K} {K} {K} {K} {K} rfl rfl rfl
"""
        if self.op in READ or self.op in ("ldpPost", "ldpOff"):
            return self.read()
        if self.op in WRITE or self.op in ("stpOff", "stpPre"):
            return self.write()
        return self.vector()

    def render(self):
        i = self.i
        proof = self.proof()
        params = "".join(f"\n    ({x} : {ty})" for x, ty in self.guards)
        mem = "m"
        if self.h.get("store"):
            d = self.h
            mem = f"(patch m {d['addr']}#64 {d['n']} {d['data']}#{8*d['n']})"
        return f"""theorem step{i} {{m : Bytes}} (edge : Edge L p{i} p{i+1}){params} :
    Segment L state p{i} p{i+1} m {mem} 1 := by
{proof}"""


IMPORTS = """JoinVecPair VectorControl VecForms JoinRead PairOff Ordered WriteUnscaled
JoinStore JoinReg Join Immediate Extend Shift Subs LogicalImm MovnAdr Csel Madd Ubfm Cbz
Tests Direct JoinThread Br JoinIndirect PageLoad Finish""".split()
OPEN = """open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle Sail OSWitness.Machine
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open SvebM1b IsaWitness.Release.Export.SvebM1b S3RebuildCfg IsaWitness.Release.Export.S3RebuildCfg KitL1 IsaWitness.Release.Export.KitL1
open IsaWitness.Forms.Impl Forms.Branch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch"""


def representatives(points):
    refs = {}
    for h in points[:-1]:
        if h["form"] != "mrs":
            refs.setdefault(h["form"], h["i"])
    return refs

def combine(parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts)//2
    return f"({combine(parts[:mid])}.append {combine(parts[mid:])})"


def static(h):
    if h.get("form") != "mrs":
        return f"(Push.wordStatic_of_ok {K} {K})"
    return f"""(DecRef.wordStatic_of_okR {K} {K} (by
      simp only [IsaWitness.Std.Release.regFields357S, IsaWitness.Std.Release.read357S,
        IsaWitness.Std.Cycle.Proof.SysGen.NotImpDefEnc, IsaWitness.Std.Cycle.Proof.NotPmxevCntrEnc]
      decide +kernel))"""


def edge(h):
    j = h["i"]
    return f"""theorem edge{j-1} : Edge L p{j-1} p{j} :=
  layoutEdge {K} {K} {K} {K}
    {static(h)} {K}
    bytes_pathPC{j} virtual_pathPC{j} {K}
"""


def checks(stage, points, refs):
    modules = []
    representatives = list(refs.items())
    for start in range(0, len(representatives), 8):
        body = ["open CertiFFI.Card.Rules.Release.Export S3RebuildCfg IsaWitness.Release.Export.S3RebuildCfg", "open SvebM1b IsaWitness.Release.Export.SvebM1b"]
        name = f"Checks{start//8}"
        modules.append("Route." + name)
        for op, index in representatives[start:start+8]:
            avoid = "rebuildAvoid ++ fpLocs"
            if op not in ("br", "ret"):
                avoid += " ++ btLocs"
            body.append(f"def w{index} := {points[index]['w']}#32")
            body.append(f"theorem avoid{index} : ChecksFor ({avoid}) w{index} := ⟨by decide +kernel, by decide +kernel⟩")
        emit(stage, name, ["Route.EndpointData", "Path.CallFrames", "Path.JoinReg"], body)
    return modules


def finish(points, refs, pieces):
    last, goal = points[-2:]
    i, j, m = last["i"], goal["i"], goal["memory"]
    return f"""theorem firstWordEq : firstWord = p0.word := by
  have e (k : Nat) (h : k < 4) : firstByte k = bytes_pathPC0 k := virtual_pathPC0 k h
  unfold firstWord
  rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide)]
  decide +kernel

theorem firstVisit : Visit L state p0 virtualByte state :=
  initialVisit p{j}.pc rfl firstWordEq.symm {static(points[0])} {K} {K} rfl rfl rfl

{edge(goal)}
theorem journey :
    ∃ xs t, Steps state xs t ∧ xs.length = {j} ∧
      (∀ u ∈ xs, u.regs._PC ≠ p{j}.pc) ∧ Visit L state p{j} m{j} t ∧
      t.regs._PC = p{j}.pc ∧ t.regs.«__ThisInstrEnc» = .__A64 := by
  have prefixRun : Segment L state p0 p{i} virtualByte {m} {i} :=
    {combine(pieces)}
  have last : Ordinary L p{i} p{j} :=
    ⟨edge{i},avoid{refs["bl"]}.cont {K} {K},{K},rfl,avoid{refs["bl"]}.keep {K}⟩
  exact prefixRun.finish firstVisit last
    (Visit.call last {last["w"] % 2**26}#26 {K} {K} {K} {K} {K} rfl rfl rfl rfl) rfl
"""


def generate(stage, points, words):
    refs = representatives(points)
    last = points[-1]["i"]
    notation = f'local notation "L" => (layout p{last}.pc)'
    common = checks(stage, points, refs)
    common.extend("Path." + n for n in IMPORTS)
    common.extend(["Path.JoinHalf", "Route.Access", "DecRef.StaticSys", "Push.Code"])
    for start in range(0, last, 64):
        body = [render_point(p) for p in points[start:min(start+64, last)]]
        emit(stage, f"Points{start//64}", ["Route.EndpointData"], body)
    pieces, modules = [], []
    for start in range(0, last-1, 16):
        stop = min(start+16, last-1)
        imports = [f"Route.Points{i}" for i in range(start//64, stop//64 + 1)]
        imports.extend(sorted({words[j] for j in range(start+1, stop+1)}))
        body = [OPEN, notation]
        applications = []
        for i in range(start, stop):
            h, q = points[i:i+2]
            step = Step(h, q, refs.get(h["form"]))
            body.extend([edge(q), step.render()])
            args = [f"edge{i}", *(f"{name}{i}" for name, _ in step.guards)]
            applications.append(f"(step{i} (m := {h['memory']}) {' '.join(args)})")
        name = f"Piece{start//16}"
        pieces.append(f"piece{start}")
        modules.append("Route." + name)
        body.append(f"""theorem piece{start} :
    Segment L state p{start} p{stop} {points[start]['memory']} {points[stop]['memory']} {stop-start} :=
  {combine(applications)}""")
        emit(stage, name, common + imports, body)
    imports = modules + list(dict.fromkeys([words[0], words[last]]))
    emit(stage, "Finish", imports, [OPEN, notation, finish(points, refs, pieces)])
