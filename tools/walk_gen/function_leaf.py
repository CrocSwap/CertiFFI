# SPDX-License-Identifier: Apache-2.0
"""Close one straight-line recorded body on its actual input state."""
from .function_entry import _camel_name, require
from .function_prefix import emit_prefix


def _writes(rows, end):
    """Match the named GPR snapshots created by the block emitter."""
    changes = []
    for i, r in enumerate(rows[:end]):
        if r.tag.startswith("st") or (r.tag in ("subImm", "addImm") and r.fields[1] == 31):
            continue
        changes.append((i+1, 2 if r.tag in ("ldp", "ldpPost") else 1))
    return changes


def _leaf_access(spec):
    """A leaf without stack traffic only needs the windows it touches."""
    fields = ["lr : s.regs.gpr[30] = a.lr", "memory : Mapped P s"]
    for buf in spec.buffers:
        i, n, d = buf.reg, buf.size, buf.align
        require(i is not None and isinstance(n, int) and buf.active == "True",
                "expected unconditional fixed register windows")
        fields += [f"reg{i} : s.regs.gpr[{i}] = a.p{i}", f"span{i} : SpanAt P a.p{i} {n} {d}"]
        if buf.writable:
            fields.append(f"writeSlice{i} : ∀ off m, off + m ≤ {n} → "
                          f"WriteNormalOK E s (a.p{i} + BitVec.ofNat 64 off) m")
    names = ",".join("h." + line.split()[0] for line in fields)
    return """structure LeafAccess (E : Env) (P : VA → Prop) (a : Args) (s : State) : Prop where
  """ + "\n  ".join(fields) + f"""

theorem Ready.leafAccess {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}}
    (h : Ready E P a s) : LeafAccess E P a s :=
  ⟨{names}⟩

"""


class Leaf:
    """Split long chains of updates into small equalities checked by Lean."""

    def __init__(self, rows, end, params):
        self.access = ""
        self.pair_frame = False
        self.widths = ()
        self.rows = rows
        self.changes = _writes(rows, end)
        self.read_only = not any(r.tag.startswith("st") for r in rows[:end])
        self.values = [n for n, _ in params]
        self.decls = []
        self.proven = {}

    def preserve(self, pc, reg, offset=None):
        names = " ".join(self.values)
        params = f" ({names} : VA)" if names else ""
        args = "base g sp fl V" + (f" {names}" if names else "")
        steps = [(i, n) for i, n in self.changes if i <= pc]
        if not steps:
            return ""
        upto, last = self.proven.get(reg, (0, None))
        require(upto <= len(steps), "out-of-order address query")
        for j in range(upto, len(steps), 32):
            chunk = steps[j:j+32]
            right = chunk[-1][0]
            key = f"keep{reg}_{right}"
            body = f"""
private theorem {key} (base : VA) (g : Vector VA 31) (sp : VA)
    (fl : Option (BitVec 4)) (V : CertiFFI.Card.Walk.Bytes){params} :
    (b0_g_{right} {args})[{reg}] = g[{reg}] := by
"""
            for i, count in reversed(chunk):
                body += f"  unfold b0_g_{i}\n"
                body += "  rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * count
            if last:
                body += f"  exact {last} {args}\n"
            self.decls.append(body)
            last = key
        self.proven[reg] = len(steps), last
        # baseOf_gpr leaves the index as the toNat of a five-bit word.
        cast = ""
        if offset is not None:
            idx = steps[-1][0]
            cast = f"    change (b0_g_{idx} {args})[{reg}] + {offset}#64 = _\n"
        return cast + f"    rw [{last} {args}]\n"

    def copied_base(self, pc, reg):
        """Follow only ordinary 64-bit register moves back to a buffer base.

        Check the entire write chain in Lean, including every unrelated update.
        """
        origin = reg
        proof = ""
        for j, count in reversed(self.changes):
            if j > pc:
                continue
            row = self.rows[j-1]
            f = row.fields
            proof += f"    unfold b0_g_{j}\n"
            dest = (f[2],f[4]) if count == 2 else (row.word & 31,)
            for rd in dest:
                if rd != origin:
                    proof += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n"
                    continue
                require(row.tag == "orr" and f[:2] == (1,0) and f[3:5] == (0,31)
                        and f[2] < 31, "expected a register copy for leaf address")
                proof += "    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide)]\n"
                proof += "    rw [mov_orr_val _ _ _ (by decide)]\n"
                origin = f[2]
        return origin, proof

    def finish(self, text, name, end):
        names = ",".join(self.values)
        bind = (names + ",") if names else ""
        lr = self.preserve(end, 30)
        pieces = text.split("theorem prefix0 ", 1)
        width = f"Indexed.width{name} i" if self.widths else "8"
        signature = f""" {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{plan : AccessPlan}}
    (base : VA) (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (placed : ∀ i < {end}, plan (pcAt base i) = some ({name}.operands i,{width})) :
    ∀ s, At E (pcAt base 0) s → Ready E P z s →
    ∃ t, Run E {end} s t ∧ At E (pcAt base {end}) t ∧
      (Mapped P t ∧ t.regs.gpr[30] = z.lr) ∧ Recorded plan E P {end} s t"""
        exact = "leafExact"
        stronger = extra = project = ""
        witness = ""
        if self.read_only or self.pair_frame:
            exact = "leafReadOnly" if self.read_only else "leafFramed"
            miss = "" if self.read_only else "¬ InFoot z.p0 32 q → "
            witness = "" if self.read_only else ",same"
            stronger = f" ∧\n      (∀ q, Untagged q → {miss}el0ReadByte? t q = el0ReadByte? s q)"
            extra = ",same"
            project = f"""
theorem leafExact{signature} := by
  intro s start h
  obtain ⟨t,run,cur,post,log,_⟩ := {exact} base good det code placed s start h
  exact ⟨t,run,cur,post,log⟩
"""
        same = """
  have same : ∀ q, Untagged q → el0ReadByte? t q = el0ReadByte? s q := by
    intro q low
    letI := IsaWitness.Release.Export.SveV1Closed.step_StepFacts
    rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset t,← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s]
    exact snap.2.2.2.2 q low""" if self.read_only else ""
        prefix = "theorem prefix0 " + pieces[1]
        head = f"theorem {exact}{signature}{stronger}"
        wrapper = ""
        call = "prefix0"
        if self.access:
            call = "prefixAccess"
            old, sep, _ = prefix.partition(" := by\n")
            require(sep and "Ready E P a s" in old, "missing leaf prefix")
            prefix = prefix.replace("prefix0", call, 1).replace("Ready E P a s", "LeafAccess E P a s", 1)
            prefix += f"""
{old} :=
  prefixAccess h.leafAccess base good det code atPC placed

"""
            access = "leafAccessFull" if stronger else "leafAccess"
            wrapper = f"""
{head} :=
  fun s start h => {access} base good det code placed s start h.leafAccess
"""
            head = head.replace(exact, access, 1).replace("Ready E P z s", "LeafAccess E P z s")
            if stronger:
                wrapper += project.replace("leafExact", "leafAccess").replace(exact, access).replace(
                    "Ready E P z s", "LeafAccess E P z s")
        return pieces[0] + "".join(self.decls) + self.access + prefix + f"""
{head} := by
  intro s start h
  obtain ⟨{bind}t,run,cur,snap,log,fill{witness}⟩ := {call} h base good det code start placed{same}
  refine ⟨t,run,cur,⟨h.memory.atSnapshot snap fill,?_⟩,log{extra}⟩
  rw [snap.2.1]
  simp only [block0_out]
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
{lr.replace("    rw", "  rw")}  exact h.lr
{wrapper}{project}
theorem leaf {{E : Env}} {{P : VA → Prop}} {{z : Args}} {{plan : AccessPlan}}
    (base : VA) (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (placed : ∀ i < {end}, plan (pcAt base i) = some ({name}.operands i,{width})) :
    RecordedContract plan E P (pcAt base 0) (pcAt base {end})
      (Ready E P z) (fun t => Mapped P t ∧ t.regs.gpr[30] = z.lr) := by
  intro s start h
  exact ⟨{end},leafExact base good det code placed s start h⟩
"""


def emit_leaf(plan, rows, fields, *, isolated=False, pair_frame=False, widths=(), leaf_access=False):
    """Pair and scalar X transfers with one exit and a preserved link register."""
    require(len(plan.blocks) == 1 and not plan.calls and not plan.spec.loops,
            "need a single leaf block")
    b, = plan.blocks
    require(b.start == b.idx == 0 and b.kind == "fall" and plan.returns == (b.end,)
            and rows[b.end].tag == "ret" and rows[b.end].fields == (30,),
            "need an ordinary RET through LR")
    require(plan.depth == plan.spec.frame, "unexpected child depth")
    if plan.depth:
        require(rows[0].tag in ("stpPre", "subImm") and rows[b.end-1].tag in ("ldpPost", "addImm"),
                "need an entry allocation and final release")
    leaf = Leaf(rows, b.end, fields[0][1])
    if leaf_access:
        require(not plan.depth, "stack access requires Ready")
        leaf.access = _leaf_access(plan.spec)
    if widths:
        from .ct0_widths import width
        require(len(rows) == len(widths) and all(width(r,w) == w for r,w in zip(rows,widths)),
                "invalid mixed leaf widths")
        leaf.widths = widths
    if pair_frame:
        from .function_spills import access
        writes = [row for row in rows[:b.end] if row.tag.startswith("st")]
        require(not plan.depth and all(row.tag == "stp" for row in writes)
                and sorted(access(row)[:2] for row in writes) == [(0,0),(0,16)],
                "expected two destination stores")
        leaf.pair_frame = True
    return emit_prefix(plan, rows, b, fields, leaf=leaf, isolated=isolated)
