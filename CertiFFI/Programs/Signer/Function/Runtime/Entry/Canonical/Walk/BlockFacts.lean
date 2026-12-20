/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Fresh

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

variable {k : LinuxK} {d : SegB.Ent} {C : Context}

theorem blockHit (eq : d.blk = a.blk) {q : VA} (hit : d.foot q) : reserve a e q := by
  obtain ⟨x,hx,h⟩ := hit
  have mem : (a.blk,40) ∈ a.stores e.sp0 := by simp [IscRt.stores]
  simp only [SegB.Ent.stores,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact Hit.inside h mem 8 (by simp) (by simp only [eq])
  · exact Hit.inside h mem 0 (by simp) (by simp [eq])
  · exact Hit.inside h mem 24 (by simp) (by simp only [eq])

theorem afterPair (h : Building C d 2 t) (space : BlockSpace d t)
    (payload : BytesAt d.V (d.blk + 4#64) d.h) :
    ReadSite t (d.blk + 4#64) 2 d.h := by
  have lo := space.low
  have low : (d.blk + 4#64).toNat + 2 ≤ 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  refine ⟨?_,?_,low,?_⟩
  · intro i hi
    have read := h.view _ (lowAdd low i hi)
    rw [el0ReadByte_seeReset] at read
    refine read.trans ?_
    have bytes : BytesAt (d.viewAt 2) (d.blk + 4#64) d.h := by
      simp only [SegB.Ent.viewAt,SegB.Ent.stepV]
      apply writeMiss payload _ low
      · simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
    exact bytes i hi
  · intro i hi
    exact space.nl _ ⟨4 + i,by omega,by rw [BitVec.add_assoc,BitVec.ofNat_add]⟩
  · have := space.al
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega

theorem keptRead {b v : VA} {n : Nat} (w : Warm a r e s)
    (run : C.Run (reserve a e) n s t) (mem : (b,8) ∈ a.words r e.pa)
    (read : Seal.WordAt s b v) : ReadSite t b 8 v := by
  have hy := List.mem_append_right (a.stores e.sp0) mem
  have low : b.toNat + 8 ≤ 2^55 := w.bound _ (List.mem_append_left _ hy)
  refine ⟨?_,?_,low,w.aligned _ hy⟩
  · intro i hi
    exact (run.frame _ (lowBit (lowAdd low i hi))
      (keepByte w ⟨_,List.mem_append_left _ mem,i,hi,rfl⟩)).trans (wordBytes read i hi)
  · intro i hi
    exact run.walk (fun u => IsaWitness.Release.Export.ReadReadyView.NormalLeaf u _)
      (fun h hop => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 h) (w.normal _ hy i hi)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
