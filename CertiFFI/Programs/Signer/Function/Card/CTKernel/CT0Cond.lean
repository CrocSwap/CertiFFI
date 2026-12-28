/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CondWord
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroDecode

/-! Paired conditional branches from the kernel decode label. -/
open IsaWitness.Release.TwoRun (DirectProgram directReady directWord direct_decode_post)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Cond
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

def word (x : Forms.Branch.BCond.Fields) := Forms.Branch.BCond.data.encode x

theorem direct {form : Form} {d : FormData form} (x : d.Fields) (g : Nat → Bool) (sec : Nat → Prop) (r0 : Regs)
    (D : State → Prop)
    (hv : FormValid d (@CensusEncQV2) IsaWitness.Release.Export.FormInventory.quiet)
    {P : List Loc} (spec : IsaWitness.Release.TwoRun.CondPair.Direct d x P) (run : DirectProgram (spec.exec.prog x))
    (incl : ∀ l ∈ kernelPub g, l ∈ P)
    (low : ∀ l ∈ P, l ∈ Loc.nzcv :: pubBound)
    (lift : ∀ s t, D s → D t → Agree (kernelPub g) s.regs t.regs → Agree P s.regs t.regs)
    (hd : ∀ s, D s → LoadInv r0 s ∧ AluExtra s ∧ featureAt s.regs .FEAT_BRBE = false) :
    let A := kernelDLab g sec (d.encode x) r0 D
    SPairM eraseValue A A (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (d.encode x)) ∧
    ∀ s, A.sinv s → ∃ t, (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s =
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
  have sub (l : Loc) (m : l ∈ pubBound) (ng : ∀ i, l ≠ .gpr i) : l ∈ kernelPub g :=
    List.mem_filter.mpr ⟨m,kernelKeep_of_ne g ng⟩
  have hp := directWord (er := eraseValue) (real := Rat) (P := P)
    (pubMem := fun p => ¬ sec p) (R := A.sinv) hv x hi see
    (incl _ (sub _ (by decide +kernel) (by intro j hj; cases hj)))
    (incl _ (kernelPub_pc _))
    (fun l hl => (by decide +kernel : ∀ l ∈ Loc.nzcv :: pubBound, isVlow l = false) l (low l hl))
    spec run
    (by intro l hl; apply incl; apply sub <;> revert l hl <;> decide +kernel)
    (incl _ (sub _ (by decide +kernel) (by intro j hj; cases hj)))
    (fun l hl => (by decide +kernel : ∀ l ∈ Loc.nzcv :: pubBound, ∀ w ∈ CycleAmbient, w.overlaps l = false)
      l (low l hl))
  constructor
  · refine SPairM.mono ?_ ?_ ?_ (fun _ _ h => h) hp
    · intro s t h
      have eg := lift s t h.2.1.2.2 h.2.2.2.2 h.1.regs
      exact ⟨⟨eg,h.1.choice,h.1.occ,h.1.mem,
        profInv_noBti (init s h.2.1).2.1,profInv_noBti (init t h.2.2).2.1⟩,
        ⟨init s h.2.1,h.2.1⟩,⟨init t h.2.2,h.2.2⟩⟩
    · intro s t h
      exact ⟨⟨fun l hl => h.1.regs l (incl l hl),h.1.choice,h.1.occ,h.1.mem,trivial,trivial⟩,h.2.1.2,h.2.2.2⟩
    · have fin (s : State) (h : I s) : EndCore s ∧ True :=
        ⟨⟨h.1.off,h.1.user,h.2.2.2.2.1,h.2.2.2.2.2.1⟩,trivial⟩
      intro s t h
      exact ⟨⟨fun l hl => h.1.regs l (incl l hl),h.1.choice,h.1.occ,h.1.mem,trivial,trivial⟩,fin s h.2.1,fin t h.2.2⟩
  intro s hs
  apply decodeExecute_ok hs.1.off
  intro pc
  obtain ⟨t,h,_⟩ := direct_decode_post (real := Rat) hi hv x spec run pc (directReady spec hi (init s hs) (see s hs)) (init s hs)
  exact ⟨t,h⟩

theorem paired (x : Forms.Branch.BCond.Fields) (g : Nat → Bool) (sec : Nat → Prop) (r0 : Regs)
    (D : State → Prop)
    (nz : ∀ s t, D s → D t → Loc.nzcv.copy s.regs t.regs = t.regs)
    (hd : ∀ s, D s → LoadInv r0 s ∧ AluExtra s ∧ featureAt s.regs .FEAT_BRBE = false) :
    let A := kernelDLab g sec (word x) r0 D
    SPairM eraseValue A A (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
    ∀ s, A.sinv s → ∃ t, (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit) s =
      .ok () t := by
  have sub (l : Loc) (m : l ∈ pubBound) (ng : ∀ i, l ≠ .gpr i) : l ∈ kernelPub g :=
    List.mem_filter.mpr ⟨m,kernelKeep_of_ne g ng⟩
  have low (l : Loc) (hl : l ∈ Loc.nzcv :: kernelPub g) : l ∈ Loc.nzcv :: pubBound :=
    List.mem_cons.mpr ((List.mem_cons.mp hl).imp_right (kernelPub_bound g l))
  have br : ∀ l ∈ IsaWitness.Release.TwoRun.CondPair.controlReads, l ∈ Loc.nzcv :: kernelPub g := by
    have b : ∀ l ∈ IsaWitness.Release.TwoRun.CondPair.controlReads, l = Loc.nzcv ∨ l ∈ pubBound ∧ ∀ i, l ≠ .gpr i := by
      decide +kernel
    intro l hl
    exact List.mem_cons.mpr ((b l hl).imp_right (fun h => sub l h.1 h.2))
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Branch.BCond.form Forms.Branch.BCond.data rfl
  refine direct (d := Forms.Branch.BCond.data) x g sec r0 D hv (IsaWitness.Release.TwoRun.CondPair.conditional x br) (.cond x.cond x.imm19)
    (fun _ h => List.mem_cons_of_mem _ h) low ?_ hd
  intro s t hs ht h l hl
  rcases List.mem_cons.mp hl with rfl|m
  · exact nz _ _ hs ht
  exact h _ m

theorem branchPub (g : Nat → Bool) :
    ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ kernelPub g := by
  have b : ∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pubBound ∧ ∀ i, l ≠ .gpr i := by decide +kernel
  intro l hl
  exact List.mem_filter.mpr ⟨(b l hl).1,kernelKeep_of_ne g (b l hl).2⟩

theorem pairedJump (x : BitVec 26) (g : Nat → Bool) (sec : Nat → Prop) (r0 : Regs)
    (D : State → Prop)
    (hd : ∀ s, D s → LoadInv r0 s ∧ AluExtra s ∧ featureAt s.regs .FEAT_BRBE = false) :
    let A := kernelDLab g sec (Forms.Branch.B.data.encode x) r0 D
    SPairM eraseValue A A (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (Forms.Branch.B.data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (Forms.Branch.B.data.encode x)) ∧
    ∀ s, A.sinv s → ∃ t, (__DecodeExecute (real := Rat) .__A64 (Forms.Branch.B.data.encode x) : SailM Unit) s =
      .ok () t := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Branch.B.form Forms.Branch.B.data rfl
  refine direct (d := Forms.Branch.B.data) x g sec r0 D hv (IsaWitness.Release.TwoRun.CondPair.jump x (kernelPub_pc g) (branchPub g)) (.jump x)
    (fun _ h => h) (fun l h => List.mem_cons_of_mem _ (kernelPub_bound g l h))
    (fun _ _ _ _ h => h) hd

theorem pairedCbz (x : Forms.Branch.CBZ.Fields) (g : Nat → Bool) (sec : Nat → Prop) (r0 : Regs)
    (D : State → Prop)
    (vis : x.Rt.toNat < 31 → g x.Rt.toNat = false)
    (hd : ∀ s, D s → LoadInv r0 s ∧ AluExtra s ∧ featureAt s.regs .FEAT_BRBE = false) :
    let A := kernelDLab g sec (Forms.Branch.CBZ.data.encode x) r0 D
    SPairM eraseValue A A (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (Forms.Branch.CBZ.data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (Forms.Branch.CBZ.data.encode x)) ∧
    ∀ s, A.sinv s → ∃ t, (__DecodeExecute (real := Rat) .__A64 (Forms.Branch.CBZ.data.encode x) : SailM Unit) s =
      .ok () t := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Branch.CBZ.form Forms.Branch.CBZ.data rfl
  refine direct (d := Forms.Branch.CBZ.data) x g sec r0 D hv (IsaWitness.Release.TwoRun.CondPair.cbz x (kernelPub_pc g) ?_ (branchPub g) ?_) (.cbz x.sf x.Rt x.imm19)
    (fun _ h => h) (fun l h => List.mem_cons_of_mem _ (kernelPub_bound g l h))
    (fun _ _ _ _ h => h) hd
  · exact List.mem_filter.mpr ⟨by decide +kernel,kernelKeep_of_ne g (by intro i h; cases h)⟩
  intro i e
  have all : ∀ j : Fin 31, Loc.gpr j ∈ pubBound := by decide +kernel
  have v : g i.val = false := e.symm ▸ vis (e ▸ i.isLt)
  exact List.mem_filter.mpr ⟨all i,by simp [kernelKeep,v]⟩
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Cond
