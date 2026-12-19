/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Tests.TwoRun.CalleeSummary.Push.MachineView
/-! C1. Transfer HeapWit's two-cell heap and its header reads to the tagged machine. -/
public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Machine
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std.Translate CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export.KitMem
open HeapWit
set_option autoImplicit false
set_option maxRecDepth 20000

theorem mirrors : Mirrors tagged HeapWit.mem (bytesOf heapW.geometry) := by
  intro x hx
  rcases hx with ⟨c,hc,hr⟩ | ⟨p,hp,hr | ⟨b,hb,hr⟩⟩ | ⟨r,hm,hr⟩
  · simp only [heapW,geom,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> exact heapBytes _ _ (by decide) x hr
  · simp only [heapW,geom,List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p
    exact heapBytes _ _ (by decide) x hr
  · simp only [heapW,geom,List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p
    simp only [page,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl <;> exact heapBytes _ _ (by decide) x hr
  · simp only [heapW,geom,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl <;> exact heapBytes _ _ (by decide) x hr

theorem heapPre : PreAt FastX tagged :=
  ⟨heapW, target, [other], owner, [ownO, borO], [v0, v1], HeapWit.mem, lowW, mirrors, fastW⟩

private theorem readObject (q : BitVec 64) (hq : Rep.InRegion B1 64 q) :
    el0ReadByte? tagged q = eW.V q :=
  heapBytes B1 64 (by decide) q hq

/-- Ent's view must be the full entry view, including unmapped addresses. -/
theorem entryOk : ({eW with V := el0ReadByte? tagged} : Ent).Ok := by
  refine ⟨okW.rc1, okW.room, okW.spAl, okW.spLo, okW.aAl, okW.aLo, okW.disjSO,
    okW.disjCS, okW.disjCO, ?_, ?_, ?_, okW.hb, okW.hl⟩
  · intro j hj
    refine (readObject _ ?_).trans (okW.vRc j hj)
    change Rep.InRegion 0x100000#64 64 (0x100000#64 + BitVec.ofNat 64 j)
    unfold Rep.InRegion
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    refine (readObject _ ?_).trans (okW.vN j hj)
    change Rep.InRegion 0x100000#64 64 (0x100008#64 + BitVec.ofNat 64 j)
    unfold Rep.InRegion
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    refine (readObject _ ?_).trans (okW.vC j hj)
    change Rep.InRegion 0x100000#64 64 (0x100010#64 + BitVec.ofNat 64 j)
    unfold Rep.InRegion
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem returnOk : ({eW with V := el0ReadByte? tagged} : Ent).RetOk := by
  change eW.RetOk
  unfold Ent.RetOk Ent.foot InFootX
  decide +kernel

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Machine
