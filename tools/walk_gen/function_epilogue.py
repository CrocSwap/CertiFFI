# SPDX-License-Identifier: Apache-2.0
"""Finish a recorded caller after its last child, stopping at the RET."""
from .program import program
import re

from .ct0_widths import width
from .encodings import signed
from .function_entry import lean_header, _camel_name, require, pointers
from .function_spills import _layout, schedule
from .record_segments import _terms


def _access(row):
    f = row.fields
    if row.tag in ("ldp", "stp", "ldpPost"):
        off = 0 if row.tag == "ldpPost" else signed(f[1], 7) * width(row)
        return f[3], off, 2 * width(row)
    require(row.tag in ("ldrU", "strU", "strbU"), "unsupported final access")
    return f[-2], f[-3] * width(row), width(row)


def _clear_paths(plan, plans):
    """Use the same placement order as throughCalls and project Clear along real edges."""
    if plans is None:
        return {_camel_name(s): "clear.in" + _camel_name(s) for _, s in plan.calls}
    from .function_chain import chain_children
    children = chain_children(plan, plans)
    paths = {plan.spec.symbol: "clear"}
    for parent in (plan, *(plans[s] for s in children)):
        for _, child in parent.calls:
            paths.setdefault(child, paths[parent.spec.symbol] + ".in" + _camel_name(child))
    return {_camel_name(s): paths[s] for s in children}


def emit_epilogue(plan, rows, fields, *, plans=None, keep=False, restore_only=False, law=False):
    last = plan.blocks[-1]
    k, start, end = last.idx, last.start, last.end
    require(plan.calls and plan.calls[-1][0]+1 == start and last.kind == "fall",
            "need straight block from last call to RET")
    spec = plan.spec
    name = _camel_name(spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    stores, saves, loads, writes = schedule(plan, rows, fields)
    _, released, split = _layout(plan, rows)
    ok, params = fields[k]
    regs = pointers(spec, rows, start-1, plan.depth)
    frame = spec.frame
    shift = plan.depth - frame
    require(regs[31] == (None, shift), "unexpected final stack depth")
    offsets = {}
    live = {}
    for i in range(start, end):
        if f"hWr_{i}" not in ok and f"hRead_{i}" not in ok:
            continue
        rn, off, size = _access(rows[i])
        if rn == 31:
            require(i not in writes, "unsupported final stack write")
            offsets[i] = None, off + (released if split and i > split[1] else 0), size
        else:
            require(19 <= rn <= 29 and rn in regs, "unknown live register")
            root, delta = regs[rn]
            require(root is not None and delta >= 0, "expected buffer anchor")
            live[rn] = f"a.p{root}" + (f" + {delta}#64" if delta else "")
            offsets[i] = root, delta + off, size
    args = "".join(f"    (reg{r} : s.regs.gpr[{r}] = {live[r]})\n" for r in sorted(live))
    restored = [r for j in loads.values() for r in saves[j]]
    kept = ""
    if keep:
        kept = "structure Sequence.Kept (s t : State) : Prop where\n  sp : t.regs.SP_EL0 = s.regs.SP_EL0\n"
        kept += "".join(f"  reg{r} : t.regs.gpr[{r}] = s.regs.gpr[{r}]\n" for r in restored)
        kept += "\n"
    text = lean_header().replace(f"public import {program().card}.WindowFacts",
        f"public import CertiFFI.Card.Entry.Consume\npublic import {ns}Sequence\npublic import {ns}Entry\npublic import {ns}Live\npublic import {ns}Spills\n"
        f"public import {program().gen}.{name}Record{k}\n"
        f"public import {program().kernel}.EC.BlockGlue")
    text += f"""
namespace {ns}
open {name}Blocks {name}Records EC IsaWitness.Std.Translate
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

{kept}theorem epilogue {{E : Env}} {{P : VA → Prop}} {{plan : AccessPlan}} {{a : Args}} {{s₀ s : State}}
    (good : E.Safe) (det : CodeDet E.code)
    (code : {name}Blocks.CodeAt E (Shared.base {name}.listing))
    (placed : ∀ i < {end}, plan (Live.loc i) = some ({name}.operands i,8))
    (h : Ready E P a s₀) (mem : Mapped P s)
    (saved : Spills.Saved (el0ReadByte? (seeReset s)) (a.stack + {shift}#64) s₀.regs.gpr)
    (walk : Walks (seeReset s₀) (seeReset s)) (stack : s.regs.SP_EL0 = a.stack + {shift}#64)
{args}    (atPC : At E (Live.loc {start}) s) :
    ∃ n t, Run E n s t ∧ At E (Live.loc {end}) t ∧ Mapped P t ∧
      t.regs.gpr[30] = a.lr ∧ {"Sequence.Kept s₀ t ∧ " if keep else ""}Recorded plan E P n s t := by
  let base := Shared.base {name}.listing
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let V := el0ReadByte? (seeReset s)
  let fl : Option (BitVec 4) := none
  have scope : SpanAt P sp {frame} 16 :=
    h.frame.subspan {shift} (by decide) stack (by decide) (by decide)
  have alignSP : (sp != ArmFull.Functions.Align_bits sp 16) = false := by
    unfold sp
    rw [stack]
    exact h.budget.alignBits {shift//16} (by decide)
  have slots : Spills.Saved V sp s₀.regs.gpr := by unfold sp; rw [stack]; exact saved
"""
    vals = [v for v, _ in params]
    xs = " ".join(["base g sp fl V", *vals])
    known, extra, addrs, past = set(), [], {}, []
    for i, (root, off, size) in offsets.items():
        write = i in writes
        parts = list(_terms(ok[f"hWr_{i}" if write else f"hRead_{i}"]))
        addrs[i] = parts[3]
        if i in loads:
            off, size = stores[loads[i]]
        ptr = "sp" if root is None else f"a.p{root}"
        span = "scope" if root is None else f"h.span{root}"
        text += f"  have span{i} : SpanAt P ({ptr} + {off}#64) {size} {width(rows[i])} := {span}.subspan {off} (by decide) rfl (by decide) (by decide)\n"
        if write:
            text += f"  have w{i} := carryWrite (h.writeSlice{root} {off} {size} (by decide)) walk\n"
            past.append(i)
            continue
        labels = [f"lo_{i}", f"hi_{i}"] if rows[i].tag.startswith("ldp") else [f"d_{i}"]
        if i in loads:
            for v, r in zip(labels, saves[loads[i]]):
                # Match the reducible address terms used by Spills.Saved.reads.
                text += f"  let {v} := s₀.regs.gpr.get ⟨{r}, by decide⟩\n"
        else:
            view = re.sub(r"\b(?:d|lo|hi)_\d+\b", lambda m: m[0] if m[0] in known else "0", parts[2])
            text += f"  have fill{i} : Filled P {view} := by\n"
            for z in reversed(past):
                text += f"    unfold b{k}_V_{z+1}\n    apply Filled.patchAt\n"
            text += "    exact mem.present\n"
            pack = "pairBytes" if len(labels) == 2 else "packedBytes"
            count = "" if len(labels) == 2 else f" (n := {size})"
            require(len(labels) == 1 or size == 16, "unsupported narrow pair load")
            text += f"  obtain ⟨{','.join(labels)},bytes{i}⟩ := CT0Decode.{pack} (f := fun j => {view} (({ptr} + {off}#64) + BitVec.ofNat 64 j)){count} (fun j hj => fill{i} _ (span{i}.covers j hj))\n"
            extra.extend(labels)
        known.update(labels)
    require(known == set(vals), "missing final memory arguments")
    if split:
        require((shift + released) % 16 == 0, "unaligned stack release")
        rel = f"b{k}_sp_{split[1]+1} {xs}"
        text += f"""  have partialSP : {rel} = sp + {released}#64 := by
    unfold b{k}_sp_{split[1]+1}
    rw [addImm_sp_val]
    rfl
  have partialAlign : ({rel} != ArmFull.Functions.Align_bits ({rel}) 16) = false := by
    rw [partialSP]
    unfold sp
    rw [stack,BitVec.add_assoc]
    exact h.budget.alignBits {(shift + released)//16} (by decide)
"""
    for i, (root, off, size) in offsets.items():
        rn, disp, _ = _access(rows[i])
        ptr = "sp" if root is None else f"a.p{root}"
        if i in loads:
            off = stores[loads[i]][0]
        text += f"  have addr{i} : {addrs[i]} = {ptr} + {off}#64 := by\n"
        if rn == 31 and split and i > split[1]:
            if rows[i].tag == "ldpPost":
                text += "    exact partialSP\n"
            else:
                text += f"    change {rel} + {disp}#64 = _\n    rw [partialSP,BitVec.add_assoc]\n    rfl\n"
        elif rn == 31:
            text += "    rw [BitVec.add_zero]\n" if rows[i].tag == "ldpPost" else "    rfl\n"
        else:
            text += "    rw [baseOf_gpr _ _ _ (by decide)]\n"
            for j in reversed(range(start, i)):
                if j in writes:
                    continue
                text += f"    unfold b{k}_g_{j+1}\n"
                text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * (2 if rows[j].tag=="ldp" else 1)
            text += f"    change s.regs.gpr[{rn}] + {disp}#64 = _\n    rw [reg{rn}]\n"
            if off != disp:
                text += "    rw [BitVec.add_assoc]; rfl\n"
    arguments = " ".join(["base g sp fl V s₀.regs.gpr", *extra])
    text += f"  have reads := Spills.Saved.reads {arguments} slots mem scope\n"
    for i in writes:
        if i >= max(loads):
            continue
        root, off, size = offsets[i]
        text += f"    (by rw [addr{i}]; exact span{i})\n"
        for z,j in loads.items():
            if z > i:
                text += f"""    (by rw [addr{i}]; unfold sp; rw [stack]
        have sep := h.apart{root}
        have lo := h.frame.low
        have hi := h.span{root}.low
        unfold Apart at *
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
"""
    text += "  obtain ⟨" + ",".join(f"read{i}" for i in loads) + "⟩ := reads\n" if len(loads)>1 else f"  have read{next(iter(loads))} := reads\n"
    text += f"  have ok : Block{k}Ok E s {xs} := by\n    constructor\n"
    for key, value in ok.items():
        what, num = key.split("_")
        i = int(num)
        if what == "hSp":
            aligned = "partialAlign" if split and i > split[1] else "alignSP"
            text += "    · " + ("intro _; " if value.startswith("stackOK") else "") + f"exact {aligned}\n"
        elif what == "hRead" and i in loads:
            text += f"    · exact read{i}\n"
        else:
            proof = {"hRead": f"⟨bytes{i},fun j hj => mem.normal _ (span{i}.covers j hj),span{i}.low⟩",
                     "hWr": f"w{i}" + (".toWriteOK" if value.startswith("WriteOK") else ""),
                     "hAl": f"beq_iff_eq.mpr span{i}.aligned"}[what]
            text += f"    · rw [addr{i}]; exact {proof}\n"
    text += f"""  obtain ⟨t,r,cur,out,log⟩ := seg{k}Body E good det s s {xs}
    code ok atPC ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩ plan (fun _ => 8) (fun j hj => placed ({start}+j) (by omega)) (fun _ _ => by decide) P
"""
    for i in offsets:
        text += f"    (by rw [addr{i}]; exact span{i})\n"
        if i in writes and ok[f"hWr_{i}"].startswith("WriteOK"):
            text += f"    (by rw [addr{i}]; exact w{i})\n"
    lr = restored.index(30)
    text += f"""  have snap : atSnap s (block{k}_out {xs}) t := out
  refine ⟨{end-start},t,r,cur,mem.atSnapshot snap ?_,?_,{"?_," if keep else ""}log⟩
  · simp only [block{k}_out]
"""
    for i in reversed(writes):
        text += f"    unfold b{k}_V_{i+1}\n    apply Filled.patchAt\n"
    text += f"""    exact mem.present
  · rw [snap.2.1]
    exact (Spills.restore {arguments}){'.2'*lr}.1.trans h.lr
"""
    if keep:
        text += f"""  · have restored := Spills.restore {arguments}
    constructor
    · rw [snap.2.2.1,h.sp,restored{'.2'*len(restored)}]
      unfold sp
      rw [stack]
      bv_omega
"""
        for j in range(len(restored)):
            text += f"    · rw [snap.2.1]; exact restored{'.2'*j}.1\n"
    text += f"end {ns}\nend\n"
    if restore_only:
        return text.replace(f"public import {ns}Sequence\n", "")
    from .function_sequence import law_open, LAW_ARGS
    context = law_open() if law else ""
    binders = LAW_ARGS if law else ""
    params = " compat fermat" if law else ""
    children = _clear_paths(plan, plans)
    sites = "".join(f"\n    (rows{c} : Standalone.{c}.Placed plan)" for c in children)
    child_args = " ".join("rows"+c for c in children)
    projections = " ".join(f"(reg{r} held)" for r in sorted(live))
    retained = "".join(
        f"\n    (fun i hi => (omitPC_away plan ({children[c]}.here i hi)).trans (rows{c} i hi))"
        for c in children)
    anchor = " {s₀ : State}" if keep else ""
    entry = "(fun s => Ready E P a s ∧ s = s₀)" if keep else "(Ready E P a)"
    before = "Mapped P t ∧ t.regs.gpr[30] = a.lr" + (" ∧ Kept s₀ t" if keep else "")
    after = "(fun t => Mapped P t ∧ Kept s₀ t)" if keep else "(Mapped P)"
    begin = "rintro s start ⟨h,rfl⟩" if keep else "intro s start h"
    carry = ""
    if keep:
        carry = "  have preserved : Kept s₀ t := by\n    constructor\n    · exact ret.sp.trans h.2.2.sp\n"
        carry += "".join(f"    · rw [ret.gpr]; exact h.2.2.reg{r}\n" for r in restored)
        carry += "  refine ⟨?_,preserved⟩\n"
    adapter = ("(fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) next (fun t h => ready t h.1 h.2) "
               "(fun _ h q => ⟨h.1,q⟩)" if keep else "(fun _ h => h) next ready (fun _ h q => ⟨h,q⟩)")
    return text.removesuffix("end\n") + f"""
namespace {ns}.Sequence
{context}open CertiFFI.Card.Entry OSWitness.Linux CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Std.Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem body {{E : Env}} {{P : VA → Prop}} {{plan : AccessPlan}} {{a : Args}}{anchor}{binders}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code)
    (code : LinkedCode E) (rows : Placed plan){sites} :
    RecordedContract plan E P (Live.loc 0) (Live.loc {end}) {entry}
      (fun t => {before}) := by
  {begin}
  obtain ⟨m,u,front,atU,held,first⟩ := throughCalls{params} k good det code h rows {child_args} start
  obtain ⟨n,t,tailRun,atT,mem,lr,{"heldRegs," if keep else ""}lastLog⟩ := epilogue good det (Live.code code) rows h
    held.mem held.saved held.walk held.sp {projections} atU
  exact ⟨m+n,t,front.append tailRun,atT,⟨mem,lr{",heldRegs" if keep else ""}⟩,first.append lastLog⟩

/-- Append the placed RET once, retaining the mapped byte view for the caller. -/
theorem returned {{E : Env}} {{P : VA → Prop}} {{plan : AccessPlan}} {{a : Args}}{anchor}{binders}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code)
    (code : LinkedCode E) (clear : Live.Clear a.lr)
    (low : a.lr.toNat < 2^55) (cont : ∃ w, E.code a.lr w)
    (rows : ∀ i < {name}.count, plan (Live.loc i) = some ({name}.operands i,8)){sites} :
    RecordedContract (omitPC plan a.lr) E P (Live.loc 0) a.lr {entry} {after} := by
  have site : RetSite E (Live.loc {end}) a.lr :=
    ⟨Live.lookup code {end} (by decide),cont,low⟩
  have front : RecordedContract (omitPC plan a.lr) E P (Live.loc 0) (Live.loc {end})
      {entry} (fun t => {before}) :=
    body{params} k good det code
    (fun i hi => (omitPC_away plan (clear.here i (Nat.lt_trans hi (by decide)))).trans
      (rows i (Nat.lt_trans hi (by decide)))){retained}
  have row : omitPC plan a.lr (Live.loc {end}) = some (.ret retX30Fields,8) :=
    (omitPC_away plan (clear.here {end} (by decide))).trans (rows {end} (by decide))
  refine front.seq (RecordedContract.ret good det site row (fun _ h => h.2{".1" if keep else ""}) ?_)
  intro s t h ret step
{carry}  refine ⟨fun q hq => step.walk.normal (h.1.normal q hq),h.1.low,?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,ret.frame]
  exact h.1.present q hq

/-- The continuation is lookahead only. Its step is charged to the caller. -/
theorem consume{"Kept" if keep else ""} {{E : Env}} {{P : VA → Prop}} {{plan : AccessPlan}} {{a : Args}}{anchor}
    {{stop : VA}} {{A Q B C : State → Prop}}{binders}
    (k : LinuxK) (good : E.Safe) (det : OpStep.CodeDet E.code)
    (code : LinkedCode E) (clear : Live.Clear a.lr)
    (low : a.lr.toNat < 2^55) (cont : ∃ w, E.code a.lr w)
    (rows : ∀ i < {name}.count, plan (Live.loc i) = some ({name}.operands i,8)){sites}
    (functional : Attach (stopAt E stop) (Live.loc 0) a.lr A Q)
    (start : Live.loc 0 ≠ stop) (exit : a.lr ≠ stop)
    (next : Timed 1 E a.lr stop B C) (ready : ∀ t, Mapped P t → {"Kept s₀ t → " if keep else ""}B t) :
    RecordedContract plan E P (Live.loc 0) a.lr (fun s => Ready E P a s ∧ {"s = s₀ ∧ " if keep else ""}A s)
      (fun t => Mapped P t ∧ Q t) :=
  Attach.afterRet functional k start exit
    (returned {"(s₀ := s₀) " if keep else ""}{params.lstrip() + " " if law else ""}k good det code clear low cont rows {child_args})
    {adapter}
end {ns}.Sequence
end
"""
