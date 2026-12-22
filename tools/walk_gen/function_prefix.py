# SPDX-License-Identifier: Apache-2.0
"""Supply recorded prefixes with current-view pair loads and proven store slices."""
from .function_entry import HEADER, ROOT, CARD, _camel_name, require
from .record_segments import _terms
import re
from .emit_block import render_blocks
from .render import EmitConfig, Span


def fields_for(plan, rows, addr, *, records=None):
    spec = plan.spec
    name = _camel_name(spec.symbol)
    span = Span(name, spec.symbol, len(rows), len(rows), name+"Text", spec.symbol, "")
    ns = ROOT+".CTKernel.Gen"
    fields = {}
    render_blocks(EmitConfig(ns=ns, import_prefix=ns, static_import="", static_open=""),
                  span, addr, rows, records=records, snapshot_fields=fields)
    return fields


def emit_prefix(plan, rows, block, fields):
    """The initial register bindings and current view are supplied by Ready."""
    spec = plan.spec
    name = _camel_name(spec.symbol)
    k = block.idx
    start = block.start
    end = block.end - int(block.kind != "fall")
    own = plan.depth - spec.frame
    require(start == 0, "need intermediate frame")
    ns = f"{CARD}.Standalone.{name}"
    ok, params = fields[k]
    vals = [n for n, _ in params]
    actual = "base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s))"
    xs = " ".join([actual, *vals])
    exists = f" ({' '.join(vals)} : VA)" if vals else ""
    header = HEADER.replace(f"public import {CARD}.WindowFacts",
        f"public import {CARD}.Standalone.{name}Entry\n"
        f"public import {ROOT}.CTKernel.Gen.{name}Record{k}\n"
        f"public import {ROOT}.CTKernel.EC.BlockGlue\n"
        f"public import {CARD}.StoppedPlacement\npublic import {CARD}.SavedPair\n"
        "public import CertiFFI.Card.Entry.AccessSpan")
    save = [i for i in range(start, end) if rows[i].tag in ("stp", "stpPre")
            and rows[i].fields[2:] == (30, 31, 29)]
    require(len(save) == int(bool(spec.frame)), "expected one FP/LR save in a framed prefix")
    extra = ""
    if save:
        at, = save
        slot = own + (0 if rows[at].tag == "stpPre" else rows[at].fields[1] * 8)
        extra = f" ∧\n      SavedPair (block{k}_out {xs}).V (a.stack + {slot}#64) s.regs.gpr[29] a.lr"
    text = header + f"""
namespace {ns}
open {name}Blocks {name}Records EC IsaWitness.Std.Translate
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Forms.Impl.Forms

theorem prefix{k} {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s : State}} {{plan : AccessPlan}}
    (h : Ready E P a s) (base : VA) (good : E.Safe) (det : CodeDet E.code)
    (code : CodeAt E base) (atPC : At E (pcAt base {start}) s)
    (placed : ∀ i < {name}.count, plan (pcAt base i) = some ({name}.operands i,8)) :
    ∃{exists} (t : State), Run E {end-start} s t ∧ At E (pcAt base {end}) t ∧
      atSnap s (block{k}_out {xs}) t ∧ Recorded plan E P {end-start} s t ∧
      Filled P (block{k}_out {xs}).V{extra} := by
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
  have filled : Filled P V := h.memory.present
"""
    seg_args, terms = [], {}
    stores = []
    loads = []
    for i in range(start, end):
        row = rows[i]
        rd = f"hRead_{i}" in ok
        wr = f"hWr_{i}" in ok
        if not (rd or wr):
            continue
        require(row.tag in ("ldp", "stp", "stpPre") and row.fields[0] == 1, "need pair access")
        _, imm, _, reg, _ = row.fields
        off = 8 * (imm if imm < 64 else imm-128)
        pre = row.tag == "stpPre"
        stack = reg == 31
        offset = (plan.depth if pre else own) + off if stack else off
        require(offset >= 0, "outside window")
        src = "h.frame" if stack else f"h.span{reg}"
        ptr = "a.stack" if stack else f"a.p{reg}"
        addr = f"({ptr} + {offset}#64)"
        text += f"  have span{i} : SpanAt P {addr} 16 8 := {src}.subspan {offset} (by decide) rfl (by decide) (by decide)\n"
        seg_args.append(f"(by rw [addr{i}]; exact span{i})")
        if wr:
            proof = "h.budget.write" if stack else f"h.writeSlice{reg}"
            text += f"  have w{i} := {proof} {offset} 16 (by decide)\n"
            stores.append(i)
            if pre:
                seg_args.append(f"(by rw [addr{i}]; exact w{i})")
        else:
            view = list(_terms(ok[f"hRead_{i}"]))[2]
            # The block definitions share all load parameters. Later loads
            # cannot occur in this view and reduce away definitionally.
            view = re.sub(r"\b(?:lo|hi)_\d+\b", lambda m: m[0] if m[0] in loads else "0#64", view)
            text += f"  have f{i} : Filled P {view} := by\n"
            if stores:
                text += "    simp only [" + ",".join(f"b{k}_V_{z+1}" for z in stores)+"]\n"
                text += f"    iterate {len(stores)} apply Filled.patchAt\n"
            text += f"""    exact filled
  obtain ⟨lo_{i},hi_{i},bytes{i}⟩ := CT0Decode.pairBytes (f := fun j =>
    {view} ({addr} + BitVec.ofNat 64 j)) (fun j hj => f{i} _ (span{i}.covers j hj))
"""
            loads.extend([f"lo_{i}", f"hi_{i}"])
        expr = list(_terms(ok[f"hRead_{i}" if rd else f"hWr_{i}"]))[3]
        terms[i] = (expr, addr, reg, off, pre, rd)
    require(loads == vals, "incomplete reads")
    full = " ".join(["base g sp fl V", *vals])
    if spec.frame:
        text += f"  have bottom : b{k}_sp_1 {full} = a.stack + {own}#64 := by\n"
        if rows[start].tag == "subImm":
            text += f"    simp only [b{k}_sp_1,subImm_sp_val,sp,h.sp]\n    change a.stack + {plan.depth}#64 - {spec.frame}#64 = _\n    bv_omega\n"
        else:
            text += f"    simp only [b{k}_sp_1,sp,h.sp,BitVec.add_assoc]\n    rfl\n"
    for i, (expr, addr, reg, off, pre, rd) in terms.items():
        text += f"  have addr{i} : {expr} = {addr} := by\n"
        if pre:
            text += "    exact bottom\n"
        elif reg == 31:
            text += f"    change b{k}_sp_1 {full} + {off}#64 = _\n    rw [bottom,BitVec.add_assoc]\n    rfl\n"
        else:
            text += "    rw [baseOf_gpr _ _ _ (by decide)]\n"
            for z in range(i-1, start-1, -1):
                prev = rows[z]
                if prev.tag.startswith("st") or (prev.tag in ("subImm", "addImm") and prev.fields[1] == 31):
                    continue
                text += f"    unfold b{k}_g_{z+1}\n"
                writes = 2 if prev.tag == "ldp" else 1
                text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * writes
            text += f"    change s.regs.gpr[{reg}] + {off}#64 = _\n    rw [h.reg{reg}]\n"
    text += f"  have ok : Block{k}Ok E s {full} := by\n    constructor\n"
    for field in ok:
        kind, num = field.split("_")
        i = int(num)
        _, _, reg, off, pre, rd = terms[i]
        if kind == "hSp":
            if pre:
                text += f"    · unfold sp; rw [h.sp]; exact h.budget.alignBits {plan.depth//16} (by decide)\n"
            else:
                text += f"    · intro _; rw [bottom]; exact h.budget.alignBits {own//16} (by decide)\n"
            continue
        if kind == "hRead":
            proof = f"⟨bytes{i},fun j hj => h.memory.normal _ (span{i}.covers j hj),span{i}.low⟩"
        elif kind == "hWr":
            proof = f"w{i}" + (".toWriteOK" if pre else "")
        elif kind == "hAl":
            proof = f"h.budget.align16_at {own//16}" if pre else f"beq_iff_eq.mpr span{i}.aligned"
        else:
            raise ValueError(field)
        text += f"    · rw [addr{i}]; exact {proof}\n"
    text += f"""  obtain ⟨t,r,cur,out,log⟩ := seg{k} E good det s {full} code ok atPC
    ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩ plan (fun _ => 8) placed (fun _ _ => by decide) P
    """+"\n    ".join(seg_args)+f"""
  have fill : Filled P (block{k}_out {full}).V := by
    simp only [block{k}_out,""" + ",".join(f"b{k}_V_{i+1}" for i in stores) + f"""]
    iterate {len(stores)} apply Filled.patchAt
    exact filled
"""
    result = vals + ["t", "r", "cur", "out", "log", "fill"]
    if save:
        text += f"  have saved : SavedPair (block{k}_out {full}).V (a.stack + {slot}#64) s.regs.gpr[29] a.lr := by\n"
        text += "    simp only [block0_out]\n"
        for i in reversed(stores):
            text += f"    unfold b{k}_V_{i+1}\n    rw [addr{i}]\n"
            if i == at:
                break
            _, _, reg, off, _, _ = terms[i]
            if reg == 31:
                sep = f"Apart.slots h.frame {own+off} {slot} (by decide) (by decide)"
            else:
                sep = f"Apart.windows h.apart{reg}.flip h.span{reg} h.frame {off} {slot} (by decide)"
            text += f"    apply SavedPair.keep _ span{at} span{i} ({sep})\n"
        text += """    rw [← h.lr,storeData_64_onGpr _ _ (by decide),storeData_64_onGpr _ _ (by decide)]
"""
        for i in reversed(range(start, at)):
            if rows[i].tag in ("stp","subImm"):
                continue
            text += f"    unfold b{k}_g_{i+1}\n"
            text += "    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]\n" * (4 if rows[i].tag == "ldp" else 2)
        text += "    exact SavedPair.store\n"
        result.append("saved")
    return text + f"  exact ⟨{','.join(result)}⟩\nend {ns}\nend\n"
