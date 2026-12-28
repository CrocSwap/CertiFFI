/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0EnvelopeInputs
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedAssembly
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks

/-! Establish the common entry values and the writable public destinations
for the envelope saves under either shared entry. -/
open IsaWitness.Release.TwoRun.StoreFrame (WriteFootprint)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open Sail
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Envelope CT0PublicStore CT0Assembly CT0Route
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

theorem commonSaves (i : Fin 2) :
    Saved 29 signer.r0.gpr[29] (state i) ∧ Saved 30 signer.r0.gpr[30] (state i) ∧
    (state i).regs.PSTATE.DIT = signer.r0.PSTATE.DIT :=
  ⟨fun _ => rfl,fun _ => rfl,rfl⟩

/-- The translation walk preserves the physical address of each writable
byte. At entry the entire range lies in the public part of the frame. -/
theorem savedFootprint (i : Fin 2) {s : State} (w : Walks (seeReset (state i)) (seeReset s))
    {va : BitVec 64} {n : Nat}
    (inside : ∀ j < n, ∃ k < 4128, 4096 ≤ k ∧ va + BitVec.ofNat 64 j = deployment.stackVA k) :
    WriteFootprint (fun p => ¬ signer.sec p) (seeReset s) va n := by
  -- Destination excludes its predicate. Excluding signer.sec selects public bytes.
  apply CT0Destination.carry (pub := signer.sec) w
  rw [reset i]
  intro j hj
  obtain ⟨k,hk,lo,eq⟩ := inside j hj
  rw [eq]
  have scope : ctWriteScope args (deployment.stackVA k) := .inl ⟨k,hk,rfl⟩
  have wr := writePA i scope
  obtain ⟨⟨p,u⟩,found,addr⟩ := Option.map_eq_some_iff.mp wr
  exact ⟨p,u,found,savedPublic 0 ⟨k,hk,lo,addr⟩⟩

theorem savedPair (i : Fin 2) {s : State} (w : Walks (seeReset (state i)) (seeReset s)) :
    WriteFootprint (fun p => ¬ signer.sec p) (seeReset s) (args.sp0 - 32#64) 16 := by
  apply savedFootprint i w
  intro j hj
  refine ⟨4096 + j,by omega,by omega,?_⟩
  change args.sp0 - 32#64 + BitVec.ofNat 64 j =
    args.sp0 - 4128#64 + BitVec.ofNat 64 (4096+j)
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc _ (-4128#64)] <;> rfl

theorem savedDIT (i : Fin 2) {s : State} (w : Walks (seeReset (state i)) (seeReset s)) :
    WriteFootprint (fun p => ¬ signer.sec p) (seeReset s) (args.sp0 - 16#64) 8 := by
  apply savedFootprint i w
  intro j hj
  refine ⟨4112 + j,by omega,by omega,?_⟩
  change args.sp0 - 16#64 + BitVec.ofNat 64 j =
    args.sp0 - 4128#64 + BitVec.ofNat 64 (4112+j)
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc _ (-4128#64)] <;> rfl

open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.ModelIface.Model IsaWitness.Std.Mem.Store
open CtEcdsaSignEnvelopeBlocks
open CertiFFI.Card.Rules.Release.TwoRun CertiFFI.Card.Rules.Release.Export

variable {p : Point} {E : Env} {r : Regs}

private theorem pairView {s : State} (sp : s.regs.SP_EL0 = args.sp0)
    (wr : WriteNormalOK E s (args.sp0 - 32#64) 16)
    (dst : WriteFootprint (fun p => ¬ signer.sec p) (seeReset s) (args.sp0 - 32#64) 16)
    (fp : Saved 29 signer.r0.gpr[29] s) (lr : Saved 30 signer.r0.gpr[30] s) :
    (Rows.selected signer 0 p).view {signer with r0 := r} E s := by
  change stackOK s.regs.SP_EL0 31 ∧ WriteNormalOK E s (s.regs.SP_EL0 + -32#64) 16 ∧
    isAligned (s.regs.SP_EL0 + -32#64) 16 = true ∧
    WriteFootprint (fun a => ¬ signer.sec a) (seeReset s) (s.regs.SP_EL0 + -32#64) 16 ∧
    Saved 29 signer.r0.gpr[29] s ∧ Saved 30 signer.r0.gpr[30] s
  rw [sp,← BitVec.sub_eq_add_neg]
  refine ⟨?_,wr,?_,dst,fp,lr⟩
  · intro _; decide +kernel
  decide +kernel

/-- At word zero the two saved registers come from the actual deployed
entry. The decode mask does not need to expose X29. -/
theorem entrySaveView (i : Fin 2)
    (wr : WriteNormalOK E (state i) (args.sp0 - 32#64) 16) :
    (Rows.selected signer 0 p).view {signer with r0 := r} E (state i) :=
  pairView (s := state i) rfl wr (savedPair i (.refl _)) (commonSaves i).1 (commonSaves i).2.1

private theorem slotAddr (rt : BitVec 5) (s : State) :
    IsaWitness.Release.TwoRun.ScalarIndex.addr (IsaWitness.Release.TwoRun.ScalarIndex.Write.str ⟨1,2,31,rt⟩) (seeReset s) =
      s.regs.SP_EL0 + 16#64 := by
  unfold IsaWitness.Release.TwoRun.ScalarIndex.addr IsaWitness.Release.TwoRun.ScalarIndex.base IsaWitness.Release.TwoRun.ScalarIndex.seen
  rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  simp only [IsaWitness.Release.TwoRun.ScalarIndex.Write.str,Bool.false_eq_true,ite_false]
  change s.regs.SP_EL0 + IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.offset ⟨1,2,31,rt⟩ = _
  exact congrArg (s.regs.SP_EL0 + ·) (by unfold IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.offset; dsimp; decide +kernel)

private theorem slotView {s : State} (i : Fin 2) (w : Walks (seeReset (state i)) (seeReset s))
    (sp : s.regs.SP_EL0 = args.sp0 - 32#64)
    (wr : WriteNormalOK E s (args.sp0 - 16#64) 8)
    (rt : BitVec 5) (v : BitVec 64) (val : Saved rt v s) :
    (saveScalar ⟨1,2,31,rt⟩ v).view {signer with r0 := r} E s := by
  simp only [saveScalar,slotAddr]
  have size : IsaWitness.Release.TwoRun.ScalarIndex.n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str ⟨1,2,31,rt⟩) = 8 := by
    simp only [IsaWitness.Release.TwoRun.ScalarIndex.n,IsaWitness.Release.TwoRun.ScalarIndex.Write.str,IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.dsz]
    change IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8
    decide +kernel
  rw [size]
  change stackOK s.regs.SP_EL0 31 ∧ WriteNormalOK E s (s.regs.SP_EL0 + 16#64) 8 ∧
    isAligned (s.regs.SP_EL0 + 16#64) 8 = true ∧
    WriteFootprint (fun a => ¬ signer.sec a) (seeReset s) (s.regs.SP_EL0 + 16#64) 8 ∧
    Saved rt v s
  rw [sp,show args.sp0 - 32#64 + 16#64 = args.sp0 - 16#64 by decide +kernel]
  refine ⟨?_,wr,?_,savedDIT i w,val⟩
  · intro _; decide +kernel
  decide +kernel

/-- The generated MRS result fixes X16 to the entry DIT value at word 3.
All other source registers may differ. -/
theorem ditSaveView {s : State} (i : Fin 2) (w : Walks (seeReset (state i)) (seeReset s))
    (sp : s.regs.SP_EL0 = args.sp0 - 32#64)
    (wr : WriteNormalOK E s (args.sp0 - 16#64) 8)
    {base : BitVec 64} {g : Vector (BitVec 64) 31} {fl : Option (BitVec 4)}
    {ssbs : BitVec 1} {V : CertiFFI.Card.Walk.Bytes}
    (snapshot : s.regs.gpr = b0_g_3 base g args.sp0 fl (state i).regs.PSTATE.DIT ssbs V) :
    (Rows.selected signer 3 p).view {signer with r0 := r} E s := by
  refine slotView (r := r) i w sp wr 16 (0#39 +++ signer.r0.PSTATE.DIT +++ 0#24) ?_
  intro _
  change s.regs.gpr[16] = _
  rw [snapshot,(commonSaves i).2.2]
  simp [b0_g_3]

/-- Word 34 writes the zero register into the same slot. -/
theorem ditClearView {s : State} (i : Fin 2) (w : Walks (seeReset (state i)) (seeReset s))
    (sp : s.regs.SP_EL0 = args.sp0 - 32#64)
    (wr : WriteNormalOK E s (args.sp0 - 16#64) 8) :
    (Rows.selected signer 34 p).view {signer with r0 := r} E s :=
  slotView (r := r) i w sp wr 31 0 (fun h => False.elim (by exact (by decide : ¬ (31#5).toNat < 31) h))

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
variable {start resume q : Point} {n : Nat}

def envelopeInputs (body : Rows.Body signer p start resume q) :
    Inputs signer p start resume q :=
  body.inputs rfl

theorem envelopeSteps (body : Rows.Body signer p start resume q)
    (inner : Certified (EntryCT2.signChild signer) CtEcdsaSignInner.listing start resume n)
    (both : ∀ i, p.holds (state i)) :
    (pairCert (envelopeInputs body) inner both).lock.steps = 806 + n :=
  pairSteps (envelopeInputs body) inner both

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
