/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.BlWord
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroDecode

/-! Paired direct calls from the kernel decode label. -/
open IsaWitness.Release.TwoRun (blReady blWord bl_decode_post)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Bl
open CT0ScIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Card.Rules.Release.TwoRun (CT0ClaimV)
open CertiFFI.Card.Walk.CT1Lift (CT1KernelCert)
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk
open KitL1
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore EndCore ObsKeep)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
open IsaWitness.Forms

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Bridge.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Forms.TwoRun
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
open CT0HundCard

def word (x : BitVec 26) := Forms.Branch.BL.data.encode x

theorem paired (x : BitVec 26) (g : Nat → Bool) (sec : Nat → Prop) (r0 : Regs)
    (D : State → Prop)
    (hd : ∀ s, D s → LoadInv r0 s ∧ AluExtra s ∧ featureAt s.regs .FEAT_BRBE = false) :
    let A := kernelDLab g sec (word x) r0 D
    SPairM eraseValue A A (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
    ∀ s, A.sinv s → ∃ t, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
      .ok () t := by
  intro A
  let I := fun s : State => StepReady s ∧ IsaWitness.Forms.TwoRun.ProfInv s.regs ∧
    ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false ∧ NonSecureCycle s.regs ∧
    featureAt s.regs .FEAT_BRBE = false
  have hi : IsaWitness.Release.TwoRun.RetBrbeF.RetStepInvF I := by
    apply IsaWitness.Release.TwoRun.RetBrbeF.RetStepInvF.of_parts
    · intro s t h hf
      obtain ⟨_, prof, impl, census, ic, ns, br⟩ := h
      exact ⟨hf.2.1,
        (CT0RetCard.retFrame_profInv hf).2 prof, (CT0RetCard.retFrame_implParams hf).2 impl,
        (CT0RetCard.retFrame_census hf).2 census, (CT0RetCard.retFrame_featureAt hf _).trans ic,
        CT0NsCard.nonSecure_retFrame hf ns, (CT0RetCard.retFrame_featureAt hf _).trans br⟩
    · exact fun _ h => h.1.off
    · exact fun _ h => h.1.user
    · exact fun _ h => h.1.cycle.emulatorOff
    · exact fun _ h => h.1.cycle.edesrZero
    · exact fun _ h => h.1.btt
    · exact fun _ h => h.2.1
    · exact fun _ h => h.2.2.2.2.2.2
    · exact fun _ h => h.2.2.1
    · exact fun _ h => h.2.2.2.1

  have init (s : State) (h : A.sinv s) : I s := by
    obtain ⟨l,⟨p,_,impl,census⟩,b⟩ := hd s h.2.2
    exact ⟨l.ready,p,impl,census,l.icntr,l.ns,b⟩
  have see (s : State) (h : A.sinv s) := (hd s h.2.2).2.1.2.1
  have link : ∀ s, I s → ∀ v, I {s with regs := Register.R30.set v s.regs} := by
    intro s h v
    obtain ⟨r,p,i,c,f,n,b⟩ := h
    have off := debugOff_writeX64' 30 v r.off
    have user := (CT0AluCard.userCtx_writeX64 s 30 v).2 r.user
    have ns := CT0NsCard.nonSecure_writeX64 30 v n
    have e : Impl.Forms.AddSubShift.writeX64 30 v s.regs = Register.R30.set v s.regs := by
      simp [Impl.Forms.AddSubShift.writeX64,Register.R30]
      ext j hj : 1
      simp [Vector.getElem_setIfInBounds,Vector.getElem_set]
    have cc := (CT0AluCard.census_writeX64 30 v s.regs).2 c
    rw [e] at off user ns cc
    exact ⟨⟨off,user,⟨r.cycle.emulatorOff,r.cycle.edesrZero⟩,r.btt⟩,p,i,cc,f,ns,b⟩
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Branch.BL.form Forms.Branch.BL.data rfl
  have sub (l : Loc) (m : l ∈ pubBound) (ng : ∀ i, l ≠ .gpr i) : l ∈ kernelPub g :=
    List.mem_filter.mpr ⟨m,kernelKeep_of_ne g ng⟩
  have hp := blWord (er := eraseValue) (real := Rat) (P := kernelPub g)
    (pubMem := fun p => ¬ sec p) (R := A.sinv) hv x hi link see
    (sub _ (by decide +kernel) (by intro j hj; cases hj)) (kernelPub_pc _)
    (fun l hl => (by decide +kernel : ∀ l ∈ pubBound, isVlow l = false) l (kernelPub_bound g l hl))
    (by intro l hl; apply sub <;> revert l hl <;> decide +kernel)
    (by intro l hl; apply sub <;> revert l hl <;> decide +kernel)
    (sub _ (by decide +kernel) (by intro j hj; cases hj))
    (fun l hl => (by decide +kernel : ∀ l ∈ pubBound, ∀ w ∈ CycleAmbient, w.overlaps l = false)
      l (kernelPub_bound g l hl))
  constructor
  · refine SPairM.mono ?_ ?_ ?_ (fun _ _ h => h) hp
    · intro s t h
      exact ⟨⟨h.1.regs,h.1.choice,h.1.occ,h.1.mem,
        profInv_noBti (init s h.2.1).2.1,profInv_noBti (init t h.2.2).2.1⟩,
        ⟨init s h.2.1,h.2.1⟩,⟨init t h.2.2,h.2.2⟩⟩
    · intro s t h
      exact ⟨⟨h.1.regs,h.1.choice,h.1.occ,h.1.mem,trivial,trivial⟩,h.2.1.2,h.2.2.2⟩
    · have fin (s : State) (h : I s) : EndCore s ∧ True :=
        ⟨⟨h.1.off,h.1.user,h.2.2.2.2.1,h.2.2.2.2.2.1⟩,trivial⟩
      intro s t h
      exact ⟨⟨h.1.regs,h.1.choice,h.1.occ,h.1.mem,trivial,trivial⟩,fin s h.2.1,fin t h.2.2⟩
  intro s hs
  apply decodeExecute_ok hs.1.off
  intro pc
  obtain ⟨t,h,_⟩ := bl_decode_post (real := Rat) hi link x pc (blReady hi (init s hs) (see s hs)) (init s hs)
  exact ⟨t,h⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Bl
