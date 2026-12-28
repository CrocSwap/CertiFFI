/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCard
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Card.Interrupt.Bytes

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k : LinuxK} {s : State} {E : Env}

theorem scope_idem (L : CtKernelLayout) (a : CtSignArgs) :
    TagClosed (ctFullScope L a) = ctFullScope L a := by
  funext q
  apply propext
  constructor
  · rintro ⟨_, ⟨v, hv, eq⟩, tag⟩
    exact ⟨v, hv, Eq.trans tag eq⟩
  · exact fun h => ⟨q, h, rfl⟩

theorem CtSignX.normal (x : CtSignX L a img F sk msg nd r k s)
    {v : VA} (hv : ctDataScope L a v) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) v := by
  apply x.system.normalData v hv
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
  exact x.resident.read v (.inr hv)

/-- EntryY rules out aliases of a writable byte and descriptor hits from every walk.
The read and write translations agree by tag consistency at the same address. -/
theorem CtSignX.storeByte (x : CtSignX L a img F sk msg nd r k s)
    (acc : EntryY.AccessOK (ctFullScope L a) k s)
    {v : VA} (hv : ctWriteScope a v) : StoreAccess s v 1 := by
  have data : ctDataScope L a v := hv.elim (fun h => .inr (.inl h))
    (fun h => .inr (.inr (.inr h)))
  have scope : ctFullScope L a v := ⟨v, .inr data, rfl⟩
  have lo := x.system.disjoint.low_half v (.inr data)
  have wf := WalkFrame.reset s
  obtain ⟨p, wr⟩ := Option.isSome_iff_exists.mp (x.resident.write v hv)
  have off : ∀ j : Nat, j < 1 → v + BitVec.ofNat 64 j = v := by
    intro j hj
    simp [show j = 0 by omega]
  have tables : ∀ (u : VA) pa, u.getLsbD 55 = false → el0ReadPA? (seeReset s) u = some pa →
      ∀ y c, cfgAt (seeReset s) y = some c → ∀ ac : Translate.Access,
      ∀ d ∈ (translate c (memOf (seeReset s)) ac y).reads, ∀ i < 8, pa ≠ d + i := by
    intro u pa low read y c cfg ac d hd i hi
    exact acc.tables u pa low (.inl ((wf.read u).symm.trans read)) y c
      ((wf.cfg y).symm.trans cfg) ac d hd i hi
  refine ⟨⟨?_, ?_, ?_⟩, ?_, by omega⟩
  · intro u low j hj pa read other
    rw [off j hj] at read
    have eq := acc.tags v v pa p scope rfl (.inl ((wf.read v).symm.trans read)) (.inr (.inl wr))
    subst pa
    have tag := acc.aliases v u p (.inl scope) wr low (.inl ((wf.read u).symm.trans other))
    exact ⟨j,hj,by rw [off j hj]; exact (aliasEq tag).symm⟩
  · intro j hj pa read y c ac cfg d hd hit
    rw [off j hj] at read
    exact tables v pa (bit55_false_of_lt_48 lo) read y c cfg ac d hd (pa-d) (by omega) (by omega)
  · intro u pa low read j hj c ac cfg
    exact tables u pa low read _ c cfg ac
  · intro j hj
    rw [off j hj]
    have h : Leak.el0WritePA? (seeReset s) v = some p := (wf.write v).trans wr
    simpa only [Leak.el0WritePA?, Option.isSome_map] using Option.isSome_iff_exists.mpr ⟨p,h⟩

theorem CtSignX.output (x : CtSignX L a img F sk msg nd r k s)
    (acc : EntryY.AccessOK (ctFullScope L a) k s) (w : E.writes = ctWriteScope a)
    (i : Nat) (hi : i < 65) : WriteOK E s (a.sig65 + BitVec.ofNat 64 i) 1 := by
  have h : ctWriteScope a (a.sig65 + BitVec.ofNat 64 i) := .inr ⟨i,hi,rfl⟩
  refine ⟨x.storeByte acc h, ?_⟩
  rintro q ⟨j,hj,tag⟩
  rw [w]
  exact ⟨_,h,by simpa [show j = 0 by omega] using tag⟩

theorem CtSignX.stack (x : CtSignX L a img F sk msg nd r k s)
    (acc : EntryY.AccessOK (ctFullScope L a) k s) (w : E.writes = ctWriteScope a) :
    CalleeFrame.ByteBudget E s (a.sp0 - 4128#64) 4128 := by
  let b := a.sp0 - 4128#64
  have room := a.sp_room
  have align := a.sp_align
  have lo := x.system.disjoint.low_half b (.inr (.inr (.inl ⟨0,by decide,by simp [b]⟩)))
  have aligned : b.toNat % 16 = 0 := by
    unfold b
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have byte : ∀ i < 4128, StoreAccess s (b + BitVec.ofNat 64 i) 1 :=
    fun i hi => x.storeByte acc (.inl ⟨i,hi,rfl⟩)
  refine ⟨⟨?_,?_,?_,?_,show b.toNat + 4128 ≤ 2^55 by omega,?_⟩,byte⟩
  · exact beq_iff_eq.mpr aligned
  · intro j _
    have al : (b + BitVec.ofNat 64 (16*j)).toNat % 16 = 0 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have eq : ArmFull.Functions.Align_bits (b + BitVec.ofNat 64 (16*j)) 16 =
        b + BitVec.ofNat 64 (16*j) := by
      apply BitVec.eq_of_toNat_eq
      rw [Mem.Store.alignBits16_toNat]
      omega
    change (b + BitVec.ofNat 64 (16*j) != ArmFull.Functions.Align_bits (b + BitVec.ofNat 64 (16*j)) 16) = false
    simp [eq]
  · exact fun i hi => x.normal (.inr (.inl ⟨i,hi,rfl⟩))
  · intro j hj
    apply StoreAccess.ofBytes
    · change (b + BitVec.ofNat 64 (16*j)).toNat + 16 ≤ 2^55
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    · intro i hi
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact byte _ (by omega)
  · rintro q ⟨i,hi,tag⟩
    rw [w]
    exact ⟨_,.inl ⟨i,hi,rfl⟩,tag⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
