# SPDX-License-Identifier: Apache-2.0
"""Restore a saved pair and record the epilogue on the actual resumed view."""
from .program import program
import re

from .function_entry import lean_header, _camel_name, require
from .function_tail import saved_offset
from .record_segments import _terms


def emit_frame(plan, rows, fields, *, live=False, raw=False):
    block = plan.blocks[-1]
    k, start, end = block.idx, block.start, block.end
    require(block.kind == "fall" and plan.returns == (end,), "need single final return")
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().card}.Standalone.{name}"
    hdr = lean_header().replace(f"public import {program().card}.WindowFacts",
        f"public import {program().card}.Standalone.{name}Tail\n"
        f"public import {program().gen}.{name}Record{k}\n"
        f"public import {program().kernel}.EC.BlockGlue\n"
        "public import CertiFFI.Card.Entry.AccessSpan")
    sp = plan.depth-plan.spec.frame
    save = saved_offset(plan, rows)
    ok, params = fields[k]
    xs = " ".join(["base g sp fl V", *(x for x, _ in params)])
    if live:
        hdr = hdr.replace("public import CertiFFI.Card.Entry.AccessSpan",
                          "public import CertiFFI.Card.Entry.AccessSpan\n"
                          "public import CertiFFI.Card.Entry.RecordedCount")
    env = "E" if live else "FunctionEntry.env"
    begin = "open Live (loc)\n" if live else ""
    args = (" {E : Env} (good : E.Safe) (det : CodeDet E.code) (linked : LinkedCode E)" if live else "")
    limit = str(end) if live else name+".count"
    contract = f"RecordedContractN plan E P {end-start}" if live else "RecordedContract plan FunctionEntry.env P"
    segment = (f"seg{k}Body E good det s s" if live
               else f"seg{k} FunctionEntry.env Standalone.safe Standalone.det s")
    code = "(Live.code linked)" if live else "code"
    placement = f"(fun j hj => rows ({start}+j) (by omega))" if live else "rows"
    witness = "" if live else f"{end-start},"
    stronger = before = ""
    if raw:
        require(live and end == start + 1 and rows[start].tag == "ldpPost" and
                rows[start].fields == (1,2,30,31,29) and sp == 0 and plan.depth == 16,
                "expected final FP/LR pop")
        args += " {before : State}"
        before = "fun s => s = before ∧ "
        stronger = """ ∧
        t.regs.SP_EL0 = s₀.regs.SP_EL0 ∧ t.regs.gpr[29] = s₀.regs.gpr[29] ∧
        (∀ i (hi : i < 29), 19 ≤ i → t.regs.gpr[i]'(by omega) = before.regs.gpr[i]'(by omega)) ∧
        (∀ q, Untagged q → el0ReadByte? t q = el0ReadByte? before q)"""
    text = hdr + f"""
namespace {ns}
open {name}Blocks {name}Records EC IsaWitness.Std.Translate
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Release.Export.KitMem SvebM1b
open IsaWitness.Forms.Impl.Forms

{begin}theorem tail{args} {{P : VA → Prop}} {{z : Args}} {{s₀ : State}} {{plan : AccessPlan}}
    (h : Ready {env} P z s₀)
    (rows : ∀ i < {limit}, plan (loc i) = some ({name}.operands i,8)) :
    {contract} (loc {start}) (loc {end}) ({before}Tail P z s₀{" s" if raw else ""})
      (fun t => Mapped P t ∧ t.regs.gpr[30] = z.lr{stronger}) := by
  {"rintro s atPC ⟨eq,live⟩; subst before" if raw else "intro s atPC live"}
  let base := Shared.base {name}.listing
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let V := el0ReadByte? (seeReset s)
  let fl : Option (BitVec 4) := none
  have aligned : (sp != ArmFull.Functions.Align_bits sp 16) = false := by
    unfold sp
    rw [live.sp]
    exact h.budget.alignBits {sp//16} (by decide)
  have filled : Filled P V := live.mem.present
"""
    accesses = {}
    stores = []
    reload = None
    for i in range(start, end):
        row = rows[i]
        read = f"hRead_{i}" in ok
        if not read and f"hWr_{i}" not in ok:
            continue
        require(row.tag in ("ldp", "ldpPost", "stp") and row.fields[0] == 1, "need pair")
        _, imm, hi, rn, lo = row.fields
        offset = imm*8 if row.tag != "ldpPost" else 0
        if read:
            require(rn == 31, "need stack load")
            ptr = f"(z.stack + {sp+offset}#64)"
            text += f"  have span{i} : SpanAt P {ptr} 16 8 := h.frame.subspan {sp+offset} (by decide) rfl (by decide) (by decide)\n"
            field = list(_terms(ok[f"hRead_{i}"]))
            view = re.sub(r"\b(?:lo|hi)_(\d+)\b", lambda m: m[0] if int(m[1]) < i else "0#64", field[2])
            if hi == 30:
                require(not stores and sp+offset == save and lo == 29, "need saved pair before writes")
                reload = i
                text += f"""  let lo_{i} := s₀.regs.gpr[29]
  let hi_{i} := z.lr
  have read{i} := live.saved.read live.mem span{i}
"""
            else:
                text += f"  have f{i} : Filled P {view} := by\n"
                if stores:
                    text += "    simp only [" + ",".join(f"b{k}_V_{z+1}" for z in stores) + "]\n"
                    text += f"    iterate {len(stores)} apply Filled.patchAt\n"
                text += f"""    exact filled
  obtain ⟨lo_{i},hi_{i},bytes{i}⟩ := CT0Decode.pairBytes (f := fun j =>
    {view} ({ptr} + BitVec.ofNat 64 j)) (fun j hj => f{i} _ (span{i}.covers j hj))
"""
        else:
            stores.append(i)
            field = list(_terms(ok[f"hWr_{i}"]))
            ptr = f"(z.p0 + {offset}#64)"
            text += f"  have span{i} : SpanAt P {ptr} 16 8 := h.span0.subspan {offset} (by decide) rfl (by decide) (by decide)\n"
        accesses[i] = field[3], ptr, offset, rn
    require(reload is not None, "missing LR reload")
    for i, (addr, ptr, offset, rn) in accesses.items():
        text += f"  have addr{i} : {addr} = {ptr} := by\n"
        if rn == 31:
            if rows[i].tag == "ldpPost":
                text += "    exact live.sp\n"
            else:
                text += f"    change sp + {offset}#64 = _\n    unfold sp; rw [live.sp,BitVec.add_assoc]; rfl\n"
        else:
            text += "    rw [baseOf_gpr _ _ _ (by decide)]\n"
            for j in reversed(range(start,i)):
                if rows[j].tag == "stp":
                    continue
                text += f"    unfold b{k}_g_{j+1}\n"
                text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * 2
            text += f"    change s.regs.gpr[{rn}] + {offset}#64 = _\n    rw [live.dst]\n"
    if stores:
        text = text.replace("(Tail P z s₀)", "(fun u => Tail P z s₀ u ∧ Walks (seeReset s₀) (seeReset u))")
        text = text.replace("  intro s atPC live", "  rintro s atPC ⟨live,front⟩")
    text += f"  have ok : Block{k}Ok {env} s {xs} := by\n    constructor\n"
    for key, value in ok.items():
        what, num = key.split("_")
        i = int(num)
        if what == "hSp":
            text += "    · " + ("intro _; " if value.startswith("stackOK") else "") + "exact aligned\n"
            continue
        proof = {"hRead": f"read{i}" if i == reload else
                 f"⟨bytes{i},fun j hj => live.mem.normal _ (span{i}.covers j hj),span{i}.low⟩",
                 "hWr": f"carryWrite (h.writeSlice0 {accesses[i][2]} 16 (by decide)) front",
                 "hAl": f"beq_iff_eq.mpr span{i}.aligned"}[what]
        text += f"    · rw [addr{i}]; exact {proof}\n"
    text += f"""  obtain ⟨t,r,cur,out,log⟩ := {segment} {xs}
    {code} ok atPC ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩ plan (fun _ => 8) {placement} (fun _ _ => by decide) P
    """ + "\n    ".join(f"(by rw [addr{i}]; exact span{i})" for i in accesses) + f"""
  have snap : atSnap s (block{k}_out {xs}) t := out
  refine ⟨{witness}t,r,cur,⟨live.mem.atSnapshot snap ?_,?_{",?_,?_,?_,?_" if raw else ""}⟩,log⟩
"""
    if stores:
        text += f"  · simp only [block{k}_out," + ",".join(f"b{k}_V_{i+1}" for i in stores) + "]\n"
        text += f"    iterate {len(stores)} apply Filled.patchAt\n    exact filled\n"
    else:
        text += "  · exact filled\n"
    text += f"  · rw [snap.2.1]\n    simp only [block{k}_out]\n"
    for j in reversed(range(reload, end)):
        row = rows[j]
        if row.tag == "stp" or (row.tag == "addImm" and row.fields[1] == 31):
            continue
        text += f"    unfold b{k}_g_{j+1}\n"
        if j == reload:
            text += "    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide)]\n"
        else:
            text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * (2 if row.tag == "ldp" else 1)
    if raw:
        text += f"""  · rw [snap.2.2.1,h.sp]
    change sp + 16#64 = _
    unfold sp
    rw [live.sp,BitVec.add_zero]
  · rw [snap.2.1]
    simp only [block{k}_out,b{k}_g_{end}]
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide),getElem_setIfInBounds_eq' _ (by decide) (by decide)]
  · intro i hi ge
    rw [snap.2.1]
    simp only [block{k}_out,b{k}_g_{end}]
    rw [getElem_setIfInBounds_ne _ (by omega) (by omega),getElem_setIfInBounds_ne _ (by omega) (by omega)]
  · intro q low
    letI := IsaWitness.Release.Export.SveV1Closed.step_StepFacts
    rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset t,snap.2.2.2.2 q low]
    exact IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s q
"""
    return text + f"end {ns}\nend\n"
