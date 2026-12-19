/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.WriteBytesV2
public import IsaWitness.ModelIface.Arch.Export.UserWritePlanMem
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Flat.FlatCore

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  {s : State} {va : BitVec 64} {n : Nat} {c : Cfg} {plan : List (Nat × Option LeafUpdate)}

theorem entryView (eq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (cfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c) {i : Nat} (hi : i < n) :
    el0ReadPA? s (va + BitVec.ofNat 64 i) = some plan[i]!.1 ∧
    el0WritePA? s (va + BitVec.ofNat 64 i) = some plan[i]!.1 ∧
    ∀ u, plan[i]!.2 = some u → u.addr ∈
      (translate c (memOf s) ⟨false,true,false,true⟩ (va + BitVec.ofNat 64 i)).reads := by
  have len := PlanProof.write_length (s := s) (va := va) (n := n) eq
  have h := PlanProof.writeEntry (s := s) (va := va) (n := n) eq cfg hi
  have get : plan.getD i (0,none) = plan[i]! := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some,
      List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some]
  rw [get] at h
  obtain ⟨u,hr⟩ := FlatCore.okResult_write_read c (memOf s) _ _ plan[i]!.1 plan[i]!.2 h
  refine ⟨?_,?_,?_⟩
  · simp [el0ReadPA?, cfg i hi, hr]
  · have hw : okResult (translate c (memOf s) ⟨false,false,true,true⟩
        (va + BitVec.ofNat 64 i)) = some plan[i]! := by
      cases he : isAligned va n
      · rw [he] at h
        exact FlatCore.okResult_aligned c (memOf s) ⟨false,false,true,false⟩ _ _ rfl h
      · rw [he] at h
        exact h
    simp [el0WritePA?, el0Write?, cfg i hi, hw]
  · intro w hw
    let ac : Translate.Access := ⟨false,false,true,isAligned va n⟩
    have upd := FlatCore.upd_addr_mem_reads c (memOf s) ac (va + BitVec.ofNat 64 i)
      (pa := plan[i]!.1) (U := w) (by unfold ac; rw [h, ← hw])
    rwa [sl.reads_acc_irrel c (memOf s) ac ⟨false,true,false,true⟩ _ rfl] at upd

theorem planByteView (eq : ArchExport.Mem.Store.writePlan s va n = some plan)
    (cfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c)
    (low : va.toNat + n ≤ 2^55) (sep : ReadDescDisjoint s)
    (inj : ReadPAInjOn s (fun x => va.toNat ≤ x.toNat ∧ x.toNat < va.toNat + n))
    {q : BitVec 64} (hq : q.toNat < 2^55) {pa : Nat} (addr : el0ReadPA? s q = some pa)
    (values : Nat → BitVec 8) :
    (plan.zipIdx.foldl (fun m (p,i) =>
      (applyUpdate c.ee m p.2).insert p.1 (values i)) s.mem)[pa]? =
      if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then some (values (q.toNat - va.toNat))
      else s.mem[pa]? := by
  have len := PlanProof.write_length (s := s) (va := va) (n := n) eq
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
    exact ⟨j,by omega,by rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hj]; rfl⟩
  have away : ∀ p ∈ plan, ∀ u, p.2 = some u → ∀ k < 8, pa ≠ u.addr + k := by
    intro p hp u hu k hk
    obtain ⟨j,hj,rfl⟩ := entry p hp
    exact sep q _ c pa (cfg j hj) addr u.addr ((entryView eq cfg hj).2.2 u hu) k hk
  have val (i : Nat) (hi : i < n) :
      (va + BitVec.ofNat 64 i).toNat = va.toNat + i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have unique (j : Nat) (hj : j < n) (e : plan[j]!.1 = pa) : q.toNat = va.toNat + j := by
    have h := (entryView eq cfg hj).1
    rw [e] at h
    have h' := inj _ (by simp only [val j hj]; omega) q pa h addr
    rw [val j hj,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h'
    exact h'
  split
  · rename_i inside
    let i := q.toNat - va.toNat
    have hi : i < n := by unfold i; omega
    have same : va + BitVec.ofNat 64 i = q := by
      apply BitVec.eq_of_toNat_eq
      rw [val i hi]
      unfold i
      omega
    have h := (entryView eq cfg hi).1
    rw [same,addr] at h
    have done := PlanProof.storeFold_at c.ee values plan 0 s.mem pa i (by omega)
      (Option.some.inj h.symm) (by
        intro j hj ne e
        have := unique j (by omega) e
        unfold i at ne
        omega) away
    simpa only [Nat.zero_add] using done
  · apply PlanProof.storeFold_away _ _ _ _ _ _ _ away
    intro p hp e
    obtain ⟨j,hj,rfl⟩ := entry p hp
    have := unique j hj e
    omega

end CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered
