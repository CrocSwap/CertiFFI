# SPDX-License-Identifier: Apache-2.0
"""Consume a linked multiplication at a reached ECDSA snapshot."""
import re

from .function_entry import _camel_name, require
from .record_limb import _words
from .record_segments import _terms
from .program import program


def _packed(s):
    return list(_terms(" ".join(s.split())))


def body(parent, child, pc, decl):
    require((pc, child.spec.symbol) in parent.calls, "not a multiplication site")
    name = _camel_name(child.spec.symbol)
    depth = child.depth
    direct = not any(b.reg is None for b in child.spec.buffers)
    require(len(child.spec.buffers) == 3 and parent.spec.frame == 496, "unexpected call frame")
    head, sep, tail = decl.partition("  intro z st atZ")
    setup, call, rest = tail.partition("  have run := linked")
    params, end, use = rest.partition("  exact run z atZ ")
    require(sep and call and end and params.startswith("Mult " if direct else "Gen "),
            "expected linked point call")
    if "(i : Nat)" in head:
        params, use = (_words(s, {"i": str(pc)}) for s in (params, use))
    require("rd.actual" in use and ("ra.actual" in use) == direct, "missing point or scalar value")
    args = _packed(params)
    slots = [s.split(" := ", 1)[1][:-1] for s in args if s.startswith(("(r := ", "(k := ", "(x := "))]
    require(len(slots) == (3 if direct else 2), "point register count")
    offsets = []
    for val in slots:
        m = re.fullmatch(r"t\.sp \+ (?:(\d+)#64|BitVec.ofNat 64 \((8\s*\*\s*\w+)\))", val)
        require(m, "expected local stack slot")
        offsets.append(m[1] or "(" + m[2] + ")")
    at = next(j for j,a in enumerate(args) if a.startswith("(Protected "))
    target = args[at]
    require(target == f"(Protected t.sp {offsets[0]} 96 {depth})", "unrecognized memory footprint")
    grants = args[at+1:-4]
    require(len(grants) == (9 if direct else 7), "point permissions")
    extra = ""
    if direct:
        laws = ""
        vals = "(point := point) ca hp (ra.actual (t := linked (pcAt base " + str(pc) + ") t) st) "
        branch = "multBranches"
        budget = "ecmultBudget"
    else:
        laws = " curve.G curve.generator"
        vals = ""
        ts = f"(Shared.base Gen.{program().listing('table')}.listing)"
        extra = f"""
  have placedTable : b = {ts} := by
    rw [hb]
    exact (show Shared.base Gen.{program().listing('point_base')}.listing = {ts} by same_base)
  have addr : tableAddress b =
      Load.layout.rodataBase + BitVec.ofNat 64 (Load.layout.gTableOff + 72) := by
    rw [placedTable]
    exact Shared.tableAt _ (by decide +kernel)
  have separate := Apart.outside full world.table (by decide) (by decide) (by
    intro j hj
    rw [← addr]
    exact table.sep _ ⟨j,hj,rfl⟩)"""
        grants[2] = "(by rw [← placedTable]; exact " + grants[2] + ")"
        require(grants[-2].startswith("(by rw [sp]; exact "), "expected table separation")
        grants[-2] = grants[-2].replace("rw [sp]", "rw [← placedTable, sp]", 1)
        grants.insert(4, f"(tableBinding im.good (Standalone.{program().listing('table')}.Live.code world.code))")
        branch = "genBranches"
        budget = "ecmultGenBudget"
    shift = 3808 - parent.spec.frame
    bot = shift - depth
    require(bot >= 0 and bot % 16 == 0, "bad nested frame")
    terms = []
    for j, (off, reg, buf) in enumerate(zip(offsets, ("dst", "src", "scalar")[:len(slots)],
                                          child.spec.buffers[:len(slots)], strict=True)):
        require(buf.reg == j, "expected contiguous argument registers")
        terms.extend([f"(gprAt_eq_getElem (s := z) (i := {j}) (by decide)).symm.trans (h{j}.trans {reg})",
            f"frame.subspan {off} (by omega) rfl (by decide) (by omega)",
            f"""(by
        change Apart (t.sp - {depth}#64) {depth} ({slots[j]}) {buf.size}
        rw [bottom,slot{j}]
        exact Apart.localSlots full {bot} ({shift} + {off}) (by omega) (by omega) (Or.inl (by omega)))"""])
        if j == 0:
            terms.append(f"slices stack {off} (by decide)")
    if not direct:
        terms.extend(["world.table", *[f"""(by
        have sub := separate.subwindows full world.table {i} 0 (u := {n}) (v := 1080)
          (by decide) (by decide)
        simp only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at sub
        rw [← {eq}] at sub
        exact sub)""" for i,n,eq in ((bot,depth,"bottom"),(shift+int(offsets[0]),96,"slot0"))]])
    fields = ",\n      ".join(terms)
    eqs = "\n".join(f"""  have slot{j} : {slot} = v.sp - 3808#64 + BitVec.ofNat 64 ({shift} + {off}) := by
    rw [live.sp,BitVec.ofNat_add]
    bv_omega""" for j,(slot,off) in enumerate(zip(slots,offsets,strict=True)))
    perm = "\n      ".join(grants)
    return f"""  intro z st atZ before bp{setup}  have mem := world.memory.walk world.sep st.1
  have full := budgetSpan world.stores access.stack
  have frame := budgetSpan world.stores (live.stack access)
  have bottom : t.sp - {depth}#64 = v.sp - 3808#64 + BitVec.ofNat 64 {bot} := by
    rw [live.sp]
    bv_omega
{eqs}{extra}
  let arg : Standalone.{name}.Args :=
    ⟨t.sp - {depth}#64,pcAt base ({pc}+1),{','.join(slots)}⟩
  have ready : Standalone.{name}.Ready E P arg z := by
    refine ⟨?_,(gprAt_eq_getElem (s := z) (i := 30) (by decide)).symm.trans lr,child,?_,mem,
      {fields}⟩
    · change z.regs.SP_EL0 = t.sp - {depth}#64 + {depth}#64
      rw [sp,BitVec.sub_add_cancel]
    · exact full.subspan {bot} (by decide) bottom (by decide) (by decide)
  obtain ⟨l,u,run,exit,⟨_,value,saved,agree⟩,log⟩ :=
    EC.Recorded{name}.sameRun pt.compat curve.law curve.embed curve.zero curve.add{laws}
      world.placed im.good im.det world.code world.stores.inside ready world.k pt.fermat
      ({budget} {perm}
        ({branch} im.good (Standalone.{name}.Live.code world.code))
        (by rw [lr]; exact {args[-4]}))
      {vals}(rd.actual (t := linked (pcAt base {pc}) t) st)
      {target} {args[-3]} {args[-2]} {args[-1]} atZ
  exact ⟨l,u,run,exit,value,saved,agree,by rw [world.common]; exact log⟩
"""
