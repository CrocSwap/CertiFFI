/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZeroBlocks
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0HundCard
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroRun
public import CertiFFI.Card.Rules.Release.Export.CT0ViewDecode

/-!
Eight concrete decode pairings and no-error proofs for the scalar zero test.
The assembly theorem still needs single-state authority at each reachable
instruction. In particular, an executable code image alone does not establish
which physical addresses are public or that the page tables are public.
-/

open IsaWitness.Release.Export.KitL1 (addSubImm_prog logical_cases selShape_cases)
open IsaWitness.Release.Export.KitTwoRunStep (regShape_run_exact selExecRegs selShape_run_exact)
open IsaWitness.Release.Export.SvebM1b (RegShape btiCases_shape regProg)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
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
variable (hidden : Nat → Bool)

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))
open IsaWitness.Forms
private theorem frames_after_bumps (ks : List Nat) (q : Prog)
    (h : (IsaWitness.Forms.Impl.BtiStep.bumps ks q).FramesOK) : q.FramesOK := by
  induction ks with
  | nil => exact h
  | cons a ks ih => cases h with | bump h => exact ih h

theorem regShape_frames
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V) (hne : d.cases ≠ [])
    {see : Int} {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    (x : d.Fields)
    (hshape : ∀ c ∈ d.cases, RegShape see ks sites W fp (c.prog Rat x)) :
    fp.Frames W := by
  have hc := List.head_mem hne
  obtain ⟨s, _, _⟩ := hv.sat _ hc
  have hf := hv.framesOk _ hc Rat x
  obtain ⟨b, eq⟩ := hshape _ hc
  rw [eq] at hf
  unfold IsaWitness.Std.BtiStep.decodePrefix at hf
  cases hf with
  | setRegs _ h =>
    have hq := frames_after_bumps _ _ h
    have hr : (regProg sites W fp).FramesOK := by
      cases b with
      | false => exact hq
      | true => cases hq with | test _ hn => exact hn
    unfold regProg at hr
    cases frames_after_bumps _ _ hr with
    | setRegs hh _ => exact hh s

theorem word5_frames : (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true word5Fields).Frames
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true word5Fields) := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid Subs.form Subs.data rfl
  exact regShape_frames (sites := [3921, 3922, 3923]) hv (by intro h; cases h) word5Fields
    (btiCases_shape _ _ _ word5Fields _ _ _ (addSubImm_prog true true word5Fields) Rat)

theorem orr_frames (x : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields)
    (hgood : IsaWitness.Forms.Impl.Forms.LogicalShift.bad
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x) = false) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x)).Frames
      (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x)) := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.form
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl
  exact regShape_frames (sites := [3957]) hv (by intro h; cases h) x
    (logical_cases .LogicalOp_ORR false false
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x _ _ hgood Rat)

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open IsaWitness.Forms.Impl.Forms.LogicalShift

theorem end_of_load_regs {s t : State} {r0 : Regs} (h : LoadInv r0 s) (eq : t.regs = s.regs) :
    EndCore t := by
  have r := stepReady_same_regs eq h.ready
  exact ⟨r.off, r.user, eq.symm ▸ h.icntr, eq.symm ▸ h.ns⟩

theorem orr_pair [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (x : Orr.Fields) (good : bad (Orr.operands x) = false)
    (f g : Nat → Bool) (sec : Nat → Prop) (r0 : Regs) (D : State → Prop)
    (mono : ∀ i, f i = true → g i = true)
    (secret : g (Orr.operands x).Rd.toNat = true)
    (extra : ∀ s, D s → IsaWitness.Forms.TwoRun.ProfInv s.regs ∧ Register.SEE.get s.regs = -1 ∧
      ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs) :
    SPairM eraseValue
      (kernelDLab f sec (Orr.data.encode x) r0 D)
      (kernelDLab f sec (Orr.data.encode x) r0 D)
      (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (Orr.data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (Orr.data.encode x)) := by
  refine orr_secret_decodeExecute_spair x good f g sec r0 D _ mono secret ?_ ?_ ?_ (orr_frames x good) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_, see, impl, census⟩ := extra s hs.2.2
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
      u.noAArch32Above, impl, u.securityEncoding, census⟩
  · intro s hs
    exact haltedAt_false_of_debugOff hs.1.off
  · intro s hs
    exact btiFault_of_btype hs.1.btype _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _)
  · intro s hs
    have w := hs.1
    have h : LoadInv r0 s := ⟨⟨w.off, w.user, ⟨w.emu, w.edesr⟩, w.btt⟩,
      hs.2.1, (extra s hs.2.2).1, w.icntr, w.ns⟩
    have ha := (loadInv_core r0).2.2.2.2 Orr.form.seeIndex s h
    have hb := loadInv_write (Orr.operands x).Rd
      (result .LogicalOp_ORR false (Orr.operands x) (Register.SEE.set Orr.form.seeIndex s.regs)).1 _ ha
    exact ⟨end_of_load_regs hb rfl, trivial⟩

open IsaWitness.Forms.TwoRun
def AluExtra (s : State) : Prop :=
  ProfInv s.regs ∧ Register.SEE.get s.regs = -1 ∧
    ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs

theorem load_of_core {r0 : Regs} {s : State} {w : BitVec 32}
    (h : WordCore w s) (walk : CertiFFI.Programs.Signer.Function.Card.LessThanBit.WalkBaseM r0 s)
    (a : AluExtra s) : LoadInv r0 s :=
  ⟨⟨h.off, h.user, ⟨h.emu, h.edesr⟩, h.btt⟩, walk, a.1, h.icntr, h.ns⟩

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
theorem agreeReset {s t : State} {pub : List Loc} (h : Agree pub s.regs t.regs) :
    Agree pub (seeReset s).regs (seeReset t).regs := by
  intro l hl
  have e := h l hl
  change l.copy { s.regs with bank_Int := s.regs.bank_Int.set .SEE (-1) }
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE (-1) } =
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE (-1) }
  have r := congrArg (fun q : Regs => {q with bank_Int := q.bank_Int.set .SEE (-1)}) e
  cases l with
  | bInt k =>
    have eq := congrArg (fun q : Regs => q.bank_Int k) e
    simp only [Loc.copy, Sail.ConcurrencyInterfaceV1.RegMap.set, ↓reduceIte] at eq
    simp only [Loc.copy]
    congr 1
    funext i
    simp only [Sail.ConcurrencyInterfaceV1.RegMap.set]
    by_cases hi : i = k
    · subst i
      split <;> simp_all
    simp [hi]
  | field f => cases f <;> simpa [Loc.copy] using r
  | _ => simpa [Loc.copy] using r

theorem resetValue (s : State) : Register.SEE.get (seeReset s).regs = -1 := by
  simp [seeReset, Register.SEE, Regs.ref_Int, Sail.ConcurrencyInterfaceV1.RegMap.set]

theorem endNZCV {s t : State} {r0 : Regs} (h : LoadInv r0 s)
    (f : BitVec 4) (eq : t.regs = IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV f s.regs) : EndCore t := by
  have hu : Debug.UserCtx t := by
    have r := h.ready.user
    constructor <;> rw [eq]
    · exact r.el0
    · exact r.aarch64
    · exact r.noAArch32Above
    · exact r.securityEncoding
    · exact r.aa64el0
    · exact r.pmuCounters
  let z := IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV f s.regs
  have off : Debug.Off {s with regs := z} := by
    refine IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree h.ready.off rfl rfl rfl ?_ rfl rfl rfl
    intro l hl
    have clear : ∀ q ∈ IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs,
        LocAlg.overlap q Loc.nzcv = false := by decide +kernel
    change l.copy s.regs (Loc.nzcv.copy z s.regs) = _
    rw [LocAlg.copy_comm _ _ (clear l hl), LocAlg.copy_self]
    rfl
  have r : StepReady {s with regs := IsaWitness.Forms.Impl.Forms.AddSubImm.setNZCV f s.regs} := by
    refine ⟨off, ?_, ⟨h.ready.cycle.emulatorOff, h.ready.cycle.edesrZero⟩, h.ready.btt⟩
    have u := h.ready.user
    exact ⟨u.el0, u.aarch64, u.noAArch32Above, u.securityEncoding, u.aa64el0, u.pmuCounters⟩
  refine ⟨(stepReady_same_regs (t := t) eq r).off, hu, ?_, ?_⟩
  · rw [eq]; exact h.icntr
  · rw [eq]; exact h.ns

theorem end5 {r0 : Regs} {s : State} (h : LoadInv r0 s) :
    EndCore { skipState [3921, 3922, 3923] (skipState [3927] { s with regs := Register.SEE.set Subs.form.seeIndex s.regs }) with
          regs := IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true word5Fields
            (Register.SEE.set Subs.form.seeIndex s.regs) } := by
  have ha := (loadInv_core r0).2.2.2.2 Subs.form.seeIndex s h
  exact endNZCV ha (IsaWitness.Forms.Impl.Forms.AddSubImm.result true true word5Fields
    (Register.SEE.set Subs.form.seeIndex s.regs)).2 rfl

theorem end6 {r0 : Regs} {s : State} (h : LoadInv r0 s)
    (off : Register.SPESampleInFlight.get s.regs = false) :
    EndCore { skipState [4095, 669] (skipState []
            { s with regs := Register.SEE.set (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex) s.regs }) with
          regs := selExecRegs true false
            (IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields)
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s.regs) } := by
  have ha := (loadInv_core r0).2.2.2.2 IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s h
  unfold selExecRegs
  dsimp only
  split
  · rename_i he
    change Register.SPESampleInFlight.get s.regs = true at he
    exact absurd (off.symm.trans he) (by decide)
  · let o := IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands word6Fields
    let r := Register.SEE.set IsaWitness.Forms.Impl.Forms.Conditional.Csinc.form.seeIndex s.regs
    let val := IsaWitness.Forms.Impl.Forms.Conditional.selectValue true false
      (IsaWitness.Forms.Impl.Forms.Conditional.holds o.condition r.PSTATE) o r
    exact end_of_load_regs (loadInv_write o.Rd val _ ha) rfl

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

def extraFor (r0 : Regs) (sec : Nat → Prop) (x : Forms.LoadStore.LdpOffset.Fields)
    (load ret : Prop) (s : State) : Prop :=
  LoadInv r0 s ∧ AluExtra s ∧ (load → LdpReadFacts (fun p => ¬ sec p) x s) ∧
    (s.regs.«__ThisInstrEnc» ≠ .__T16) ∧ (ret → featureAt s.regs .FEAT_BRBE = false)

def extraAt (r0 : Regs) (sec : Nat → Prop) (k : Nat) : State → Prop :=
  extraFor r0 sec (pairFields k) (k < 2) (k = 7)

def pairedAt (sec : Nat → Prop) (r0 : Regs) (k : Nat) : Prop :=
  SPairM eraseValue
    (kernelDLab (callerGpr hidden k) sec (CtScIsZero.words k) r0 (extraAt r0 sec k))
    (kernelDLab (callerGpr hidden k) sec (CtScIsZero.words k) r0 (extraAt r0 sec k))
    (kernelELab (callerGpr hidden (k+1)) sec (fun _ => True)) Eq
    (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words k) : SailM Unit)
    (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words k))

theorem ret_pair_between (g : Nat → Bool)
    (lo : ∀ l ∈ kernelPub (callerGpr (fun _ => true) 7), l ∈ kernelPub g)
    (hiPub : ∀ l ∈ kernelPub g, l ∈ kernelPub (scIsZeroSecGpr 0))
    (sec : Nat → Prop) (r0 : Regs) :
    SPairM eraseValue
      (kernelDLab g sec (CtScIsZero.words 7) r0 (extraAt r0 sec 7))
      (kernelDLab g sec (CtScIsZero.words 7) r0 (extraAt r0 sec 7))
      (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 7) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 7)) := by
  let I := fun s : State => StepReady s ∧ IsaWitness.Forms.TwoRun.ProfInv s.regs ∧
    ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false ∧ NonSecureCycle s.regs ∧
    featureAt s.regs .FEAT_BRBE = false
  have hi : CT0RetCard.RetStepInvF I := by
    apply CT0RetCard.RetStepInvF.of_parts
    · intro s t h hf
      obtain ⟨_, prof, impl, census, ic, ns, br⟩ := h
      exact ⟨⟨hf.off, hf.user, ⟨hf.emulatorOff, hf.edesrZero⟩, hf.btt⟩,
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
  refine ret_decodeExecute_spair g lo hiPub sec r0 _ _ I hi ?_ ?_
  · intro s hs
    obtain ⟨prof, see, impl, census⟩ := hs.2.1
    exact ⟨⟨hs.1.ready, prof, impl, census, hs.1.icntr, hs.1.ns, hs.2.2.2.2 rfl⟩, see⟩
  · intro s h
    exact ⟨⟨h.1.off, h.1.user, h.2.2.2.2.1, h.2.2.2.2.2.1⟩, trivial⟩

theorem ret_pair (sec : Nat → Prop) (r0 : Regs) : pairedAt hidden sec r0 7 := by
  refine ret_pair_between _ (callerPub_sup hidden 7) ?_ sec r0
  exact kernelPub_mono (by intro i h; simp [scIsZeroSecGpr] at h; simp [callerGpr, scIsZeroSecGpr, h])

theorem paired_all (sec : Nat → Prop) (r0 : Regs) (k : Nat) (hk : k < 8) :
    pairedAt hidden sec r0 k := by
  by_cases h : k < 2
  · refine pair_decodeExecute_spair hidden k h sec r0 _ (fun _ x => ⟨x.1, x.2.2.1 h⟩) ?_
    intro s hs
    have u := hs.1.user
    obtain ⟨_, see, impl, census⟩ := hs.2.2.2.1
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
      u.noAArch32Above, impl, u.securityEncoding, census⟩
  have cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · unfold pairedAt
    rw [← word2_encode]
    exact orr_pair word2Fields (by decide) _ _ sec r0 _ (callerGpr_mono hidden 2 (by decide))
      rfl (fun _ a => a.2.1)
  · unfold pairedAt
    rw [← word3_encode]
    exact orr_pair word3Fields (by decide) _ _ sec r0 _ (callerGpr_mono hidden 3 (by decide))
      rfl (fun _ a => a.2.1)
  · unfold pairedAt
    rw [← word4_encode]
    exact orr_pair word4Fields (by decide) _ _ sec r0 _ (callerGpr_mono hidden 4 (by decide))
      rfl (fun _ a => a.2.1)
  · refine word5_decodeExecute_spair hidden sec r0 _ _ ?_ (fun _ x => haltedAt_false_of_debugOff x.1.off)
      (fun _ x => btiFault_of_btype x.1.btype _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _)) word5_frames
      (fun _ x => ⟨end5 x.2.2.1, trivial⟩)
    intro s hs
    have u := hs.1.user
    obtain ⟨_, see, impl, census⟩ := hs.2.2.2.1
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
      u.noAArch32Above, impl, u.securityEncoding, census⟩
  · refine word6_decodeExecute_spair hidden sec r0 _ _ ?_ (fun _ x => haltedAt_false_of_debugOff x.1.off)
      (fun _ x => btiFault_of_btype x.1.btype _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _))
      (fun _ x => ⟨end6 x.2.2.1 x.1.off.speIdle, trivial⟩)
    intro s hs
    have u := hs.1.user
    obtain ⟨_, see, impl, census⟩ := hs.2.2.2.1
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
      u.noAArch32Above, impl, u.securityEncoding, census⟩
  · exact ret_pair hidden sec r0

open CT0HundCard

theorem form_ok {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop}
    {V : Prog → Prop} (hv : FormValid d Q V) (x : d.Fields) {s : State}
    (off : Debug.Off s) (hu : UserReady form s)
    (run : ∀ c ∈ d.cases, ∃ t, (c.prog Rat x).run s = .ok () t) :
    ∃ t, (__DecodeExecute (real := Rat) .__A64 (d.encode x) : SailM Unit) s = .ok () t := by
  apply decodeExecute_ok off
  intro pc
  obtain ⟨c, hc, ctx⟩ := hv.covers s hu
  have st := hv.step
  unfold FormData.Step at st
  obtain ⟨t, ht⟩ := run c hc
  refine ⟨t, ?_⟩
  split at st <;> exact (st c hc Rat x pc s hu ctx).trans ht

private theorem orr_ok (x : Orr.Fields) (good : bad (Orr.operands x) = false)
    {s : State} (off : Debug.Off s) (u : Debug.UserCtx s) (a : AluExtra s) :
    ∃ t, (__DecodeExecute (real := Rat) .__A64 (Orr.data.encode x) : SailM Unit) s = .ok () t := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid Orr.form Orr.data rfl
  refine form_ok hv x off ?_ ?_
  · obtain ⟨_, see, impl, census⟩ := a
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
      u.noAArch32Above, impl, u.securityEncoding, census⟩
  · intro c hc
    exact ⟨_, regShape_run_exact (sites := [3957])
      (logical_cases .LogicalOp_ORR false false Orr.operands x _ _ good Rat c hc) s
      (btiFault_of_btype a.1.1 _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _))⟩

theorem ok_all (sec : Nat → Prop) (r0 : Regs) (k : Nat) (hk : k < 8) (s : State)
    (hs : (kernelDLab (callerGpr hidden k) sec (CtScIsZero.words k) r0 (extraAt r0 sec k)).sinv s) :
    ∃ t, (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words k) : SailM Unit) s = .ok () t := by
  have u := hs.1.user
  have off := hs.1.off
  have a := hs.2.2.2.1
  obtain ⟨prof, see, impl, census⟩ := a
  by_cases h : k < 2
  · refine ldpDecodeExecute_ok _ (pairFields k) ?_ (hs.2.2.2.2.1 h) ?_ prof.1 off
    · have hc : k = 0 ∨ k = 1 := by omega
      rcases hc with rfl | rfl <;> decide +kernel
    · exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
        u.noAArch32Above, impl, u.securityEncoding, census⟩
  have hc : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← word2_encode]; exact orr_ok word2Fields (by decide) off u hs.2.2.2.1
  · rw [← word3_encode]; exact orr_ok word3Fields (by decide) off u hs.2.2.2.1
  · rw [← word4_encode]; exact orr_ok word4Fields (by decide) off u hs.2.2.2.1
  · rw [← word5_encode]
    have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid Subs.form Subs.data rfl
    refine form_ok hv word5Fields off ?_ ?_
    · exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
        u.noAArch32Above, impl, u.securityEncoding, census⟩
    · intro c hc
      exact ⟨_, regShape_run_exact (sites := [3921,3922,3923])
        (btiCases_shape _ _ _ word5Fields _ _ _ (addSubImm_prog true true word5Fields) Rat c hc) s
        (btiFault_of_btype prof.1 _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _))⟩
  · rw [← word6_encode]
    have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
      Impl.Forms.Conditional.Csinc.form Impl.Forms.Conditional.Csinc.data rfl
    refine form_ok hv word6Fields off ?_ ?_
    · exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
        u.noAArch32Above, impl, u.securityEncoding, census⟩
    · intro c hc
      exact ⟨_, selShape_run_exact
        (selShape_cases true false Impl.Forms.Conditional.Csinc.operands
          Impl.Forms.Conditional.Csinc.form.seeIndex [] word6Fields Rat c hc) s
        (btiFault_of_btype prof.1 _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _))⟩
  · have enc : Impl.Forms.Branch.RET.data.encode retFields = CtScIsZero.words 7 := by decide +kernel
    rw [← enc]
    apply decodeExecute_ok off
    intro pc
    refine IsaWitness.Release.TwoRun.ret_decode_ok_ready retFields pc ?_
      (btiFault_of_btype prof.1) hs.2.2.1.ready prof.2
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ (by decide), (fun k hk => nomatch hk),
      u.noAArch32Above, impl, u.securityEncoding, census⟩

open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open ObsKeepFacts
open IsaWitness.Std.Translate IsaWitness.ModelIface.Step.TwoRun

theorem extra_keep {r0 : Regs} {sec : Nat → Prop} {x : Forms.LoadStore.LdpOffset.Fields}
    {load ret : Prop} {w : BitVec 32} {s t : State}
    (h : extraFor r0 sec x load ret s) (hk : ObsKeep s t) (wc : WordCore w t)
    (enc : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (carry : LdpReadFacts (fun p => ¬ sec p) x s →
      LdpReadFacts (fun p => ¬ sec p) x t) :
    extraFor r0 sec x load ret t := by
  have a : AluExtra t :=
    ⟨⟨wc.btype, (featureAt_of_obsKeep hk _).trans h.2.1.1.2⟩, hk.see.trans h.2.1.2.1,
      implParams_of_obsKeep hk h.2.1.2.2.1, census_of_obsKeep hk h.2.1.2.2.2⟩
  refine ⟨load_of_core wc (walkBaseM_obs hk h.1.walk) a, a, fun lt => carry (h.2.2.1 lt),
    enc, fun eq => (featureAt_of_obsKeep hk _).trans (h.2.2.2.2 eq)⟩

theorem extra_reg {r0 : Regs} {sec : Nat → Prop} {x : Forms.LoadStore.LdpOffset.Fields}
    {load ret : Prop} {w : BitVec 32} {s t : State}
    (h : extraFor r0 sec x load ret s) (hk : ObsKeep s t) (hm : t.mem = s.mem)
    (he : t.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∨ t.regs.«__ThisInstrEnc» = .__A64)
    (wc : WordCore w t) : extraFor r0 sec x load ret t := by
  refine extra_keep h hk wc ?_ (fun x =>
    LdpFactsObs.ldpReadFacts_obsKeep hk hm he h.2.2.2.1 wc (va_eq hk _) x)
  rcases he with e | e
  · rw [e]; exact h.2.2.2.1
  · rw [e]; intro heq; cases heq

theorem extra_fetch {r0 : Regs} {sec : Nat → Prop} {x : Forms.LoadStore.LdpOffset.Fields}
    {load ret : Prop} {w : BitVec 32} {s t : State}
    {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : extraFor r0 sec x load ret s) (hk : ObsKeep s t)
    (hc : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (hok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (hr : t.regs = fetchInstrRegs s.regs
      (fetchInstrGp (translate c (memOf s) fetchAccess s.regs._PC)))
    (hm : t.mem = applyUpdate c.ee s.mem upd)
    (wc : WordCore w t) : extraFor r0 sec x load ret t := by
  refine extra_keep h hk wc ?_ (fun x =>
    LdpFactsObs.ldpReadFacts_fetchObs hk hc hok hr hm h.2.2.2.1 wc (va_eq hk _) x)
  rw [hr, LdpFactsObs.fetchInstrRegs_enc]
  exact h.2.2.2.1

open CertiFFI.Card.Rules.Release.TwoRun (ct0ClaimV_iff)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (ct0V_of_words)
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CtScIsZeroBlocks

def AuthorityFor (sec : Nat → Prop) (r0 : Regs) (mask : Nat → Bool) (w : BitVec 32)
    (D : State → Prop) (s : State) : Prop :=
  (kernelDLab mask sec w r0 D).sinv (seeReset s) ∧ FetchReady (fun p => ¬ sec p) (seeReset s)

def Authority (sec : Nat → Prop) (r0 : Regs) (k : Nat) : State → Prop :=
  AuthorityFor sec r0 (callerGpr hidden k) (CtScIsZero.words k) (extraAt r0 sec k)

/-- Straight-line transport for register operations, offset loads and a final return. -/
def leafCert {txt : Listing.Text} (spec : TwoRunTable.CT1ListingSpec txt)
    (mask : Nat → Nat → Bool) (mono : ∀ k, k < txt.count → ∀ i, mask k i = true → mask (k+1) i = true)
    (sec : Nat → Prop) (r0 : Regs) (P : State → Prop)
    (x : Nat → Forms.LoadStore.LdpOffset.Fields) (load ret : Nat → Prop)
    (prog : ∀ k, k < txt.count → ∀ s, reached P k s → ∃ t, UserCycle Rat fullInventory s t)
    (auth : ∀ k, k < txt.count → ∀ s, reached P k s →
      AuthorityFor sec r0 (mask k) (txt.words k) (extraFor r0 sec (x k) (load k) (ret k)) s)
    (decode : ∀ k, k < txt.count →
      let D := kernelDLab (mask k) sec (txt.words k) r0 (extraFor r0 sec (x k) (load k) (ret k))
      SPairM eraseValue D D (kernelELab (mask (k+1)) sec (fun _ => True)) Eq
        (__DecodeExecute (real := Rat) .__A64 (txt.words k) : SailM Unit)
        (__DecodeExecute (real := Rat) .__A64 (txt.words k)) ∧
      ∀ s, D.sinv s → ∃ t, (__DecodeExecute (real := Rat) .__A64 (txt.words k) : SailM Unit) s = .ok () t) :
    CT0FnCert [txt] (kernelLLab (mask 0) sec (reached P 0))
      (kernelLLab (mask txt.count) sec (reached P txt.count)) := by
  let extra := fun k => extraFor r0 sec (x k) (load k) (ret k)
  let L := fun k => kernelLLab (mask k) sec (reached P k)
  refine CT0FnCert.straightLeaf spec L txt.count ?_
  intro k hk
  let D := kernelDLab (mask k) sec (txt.words k) r0 (extra k)
  let B := kernelELab (mask (k+1)) sec (fun _ => True)
  apply lockstepCert_of_ct0ClaimV_one (L := fun i => L (k + i))
  refine ct0ClaimV_iff.mpr ?_
  have hh := ct0V_of_words (real := Rat) (inv := fullInventory)
    (L := fun i => L (k + i)) (D := fun _ => D) (E := fun _ => B)
    (w := fun _ => txt.words k) (N := 1)
    (fun _ _ => (decode k hk).1) (fun _ _ => (decode k hk).2)
    (by
      intro i hi s t h
      have : i = 0 := by omega
      subst i
      have a := auth k hk s h.2.1
      have b := auth k hk t h.2.2
      exact ⟨⟨⟨agreeReset (s := s) (t := t) h.1.regs, h.1.choice, h.1.occ, h.1.mem,
        trivial, trivial⟩, a.1, b.1⟩, a.2, b.2⟩)
    (fun _ _ _ _ h e => reached_up h e)
    (by intro i hi; have : i = 0 := by omega
        subst i
        intro s hs
        obtain ⟨a, ha, run⟩ := hs
        exact prog k hk s ⟨a, ha, run⟩)
    (by intro i hi; have : i = 0 := by omega
        subst i; rfl)
    (by
      intro i hi s t h
      have : i = 0 := by omega
      subst i
      exact ⟨fun l hl => h.regs l (kernelPub_mono (mono k hk) l hl),
        h.choice, h.occ, h.mem, trivial, trivial⟩)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
    (fun _ _ _ _ h o m e w => ⟨w, walkBaseM_obs o h.2.1, extra_reg h.2.2 o m e w⟩)
    (fun _ _ _ _ _ _ _ h o c p r m w => ⟨w, walkBaseM_obs o h.2.1, extra_fetch h.2.2 o c p r m w⟩)
    (fun _ _ _ _ h => kernelD_walk h)
    (fun _ _ => kernelPub_pc _) (fun _ _ => kernelPub_ok _) (fun _ _ => kernelPub_ok _)
    (fun _ _ => kernelPub_ctl _) (fun _ _ => kernelPub_bound _) (fun _ _ => kernelPub_bound _)
  exact hh.2

def certOfAuthority (E : Env) (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    (sec : Nat → Prop) (r0 : Regs)
    (P : State → Prop) (start : ∀ s, P s → scIsZeroStart E base retPC s)
    (auth : ∀ k, k < 8 → ∀ s, reached P k s → Authority hidden sec r0 k s) :
    CT0FnCert [CtScIsZero.listing]
      (kernelLLab (callerGpr hidden 0) sec (reached P 0))
      (kernelLLab (callerGpr hidden 8) sec (reached P 8)) := by
  refine leafCert CtScIsZero.ct1_spec (callerGpr hidden) (callerGpr_mono hidden)
    sec r0 P pairFields (fun k => k < 2) (fun k => k = 7) ?_ auth
    (fun k hk => ⟨paired_all hidden sec r0 k hk, ok_all hidden sec r0 k hk⟩)
  rintro k hk s ⟨a, ha, run⟩
  exact scIsZero_progress E good det code back k hk s ⟨a, start a ha, run⟩

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (WalkBaseM)

structure Physical (sec : Nat → Prop) (r0 : Regs) (u : State) : Prop where
  walk : WalkBaseM r0 u
  ic : featureAt u.regs .FEAT_PMUv3_ICNTR = false
  gcs : featureAt u.regs .FEAT_GCS = false
  enc : u.regs.«__ThisInstrEnc» ≠ .__T16
  tab : TablesPublic (fun p => ¬ sec p) { u with regs := fetchInstrRegs u.regs none }
  code : ∀ (c : Cfg) pa upd, cfgAt u u.regs._PC = some c →
    okResult (translate c (memOf u) fetchAccess u.regs._PC) = some (pa, upd) →
    ∀ i < 4, ¬ sec (pa + i)
  regime : ∀ c : Cfg, cfgAt u u.regs._PC = some c → c.regime = .Regime_EL20
  zero : u.regs.PSTATE.BTYPE = 0#2

structure PairSource (u : State) (va : BitVec 64) : Prop where
  aligned : va.toNat % 8 = 0
  low : va.toNat + 16 ≤ 2 ^ 55
  bytes : ∀ i < 16, (el0ReadByte? u (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (va + BitVec.ofNat 64 i)

theorem authorityFor_cursor {sec : Nat → Prop} {r0 : Regs} {x : Forms.LoadStore.LdpOffset.Fields}
    {load ret : Prop} {w : BitVec 32} {mask : Nat → Bool} {s : State}
    {E : Env} {pc : BitVec 64} (cur : Cursor E.code s pc w)
    (p : Physical sec r0 (seeReset s))
    (ld : load → PairSource (seeReset s) (ldpVA x (seeReset s).regs))
    :
    AuthorityFor sec r0 mask w (extraFor r0 sec x load ret) s := by
  obtain ⟨c, a, f, b⟩ := cur.ready.start
  have H := b.H
  obtain ⟨b0,b1,b2,b3,eq,code⟩ := cur.ready.code
  have pcEq : (seeReset s).regs._PC = pc := cur.ready.atPC
  rw [← pcEq] at code
  have fr : FetchReady (fun x => ¬ sec x) (seeReset s) := by
    refine LineCert.FetchReadyOfReady.fetchReady_of_s3 _ H
      (IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code) ?_ p.tab p.code p.regime
    rw [pcEq]; exact cur.ready.aligned
  have w : WordCore w (seeReset s) :=
    ⟨⟨b0,b1,b2,b3,code,eq⟩, H.ready.cfg.debugOff, ⟨H.ready.el0, H.ready.aarch64,
      H.ready.noAArch32Above, H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
      H.intCfg.2.1, cur.ready.quiet, H.syncCfg.2.1, H.hnoReset, H.ready.cfg.cycleReady.edesrZero,
      p.ic, H.ready.cfg.cycleReady.emulatorOff, H.nonSecure, p.zero, cur.sep⟩
  have ax : AluExtra (seeReset s) := ⟨⟨p.zero, p.gcs⟩, resetValue s,
    H.ready.implementationParameters, H.ready.census⟩
  refine ⟨⟨w, p.walk, load_of_core w p.walk ax, ax, ?_, p.enc,
    fun _ => H.intCfg.1.2.2.2.2.2.2.1⟩, fr⟩
  intro h
  have src := ld h
  exact ⟨IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr H p.enc _ src.aligned src.low, H.hdataBacked,
    cur.sep, H.memCfg.lse2, src.low, src.bytes, src.normal⟩

theorem authority_of_cursor {sec : Nat → Prop} {r0 : Regs} {k : Nat} {s : State}
    {E : Env} {pc : BitVec 64} (cur : Cursor E.code s pc (CtScIsZero.words k))
    (p : Physical sec r0 (seeReset s))
    (ld : k < 2 → PairSource (seeReset s) (ldpVA (pairFields k) (seeReset s).regs))
    :
    Authority hidden sec r0 k s := by
  exact authorityFor_cursor (E := E) cur p ld

open CertiFFI.Card.Rules.Std.Cycle (RunG)

theorem same_run {n : Nat} {a s t : State}
    (x : RunG (UserCycle Rat fullInventory) n a s)
    (y : RunG (UserCycle Rat fullInventory) n a t) : s = t := by
  induction x with
  | zero => cases y; rfl
  | succ h _ ih =>
    cases y with
    | succ h' tail =>
      cases userCycle_det h h'
      exact ih tail

theorem sourceOfRead {a s : State} {g : Vector (BitVec 64) 31} {sp va : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {d : BitVec (16 * 8)}
    (st : atState a g sp fl V s) (h : ReadOK a V va 16 d)
    (al : va.toNat % 8 = 0) : PairSource (seeReset s) va := by
  refine ⟨al, h.low, ?_, fun i hi => st.1.normal (h.normal i hi)⟩
  intro i hi
  rw [bytes_of_readOK st h i hi]
  rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
theorem prefixFacts {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base)
    {k : Nat} (hk : k < 8) {a s : State}
    (start : scIsZeroStart E base retPC a)
    (al : a.regs.gpr[0].toNat % 8 = 0)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScIsZero.words k) ∧
    (k < 2 → PairSource (seeReset s) (ldpVA (pairFields k) (seeReset s).regs) ∧
      ∃ lo hi, LineCert.LdpView (ldpVA (pairFields k) (seeReset s).regs) lo hi (seeReset s)) := by
  obtain ⟨ha, g, sp, fl, V, lo, hi, lo', hi', st, ok, _⟩ := start
  rw [st.2.1] at al
  have facts : Region.Run E k a s ∧ At E (pcAt base k) s ∧
      block0State a base g sp fl V lo hi lo' hi' k s := by
    by_cases z : k = 0
    · subst k
      cases run
      exact ⟨Region.Run.refl _ _, ha, st⟩
    obtain ⟨u, r, reg, hat, hst⟩ := block0Prefix E good det a base g sp fl V lo hi lo' hi'
      code ok k (by omega) (by omega) a ha st
    cases same_run run r
    rw [Nat.zero_add] at hat
    exact ⟨reg, hat, hst⟩
  obtain ⟨reg, ⟨_, w, hw, cur⟩, ss⟩ := facts
  rw [det _ _ _ hw (code k hk)] at cur
  refine ⟨reg, cur, ?_⟩
  intro h
  have cases01 : k = 0 ∨ k = 1 := by omega
  rcases cases01 with rfl | rfl
  · change atState a g sp fl V s at ss
    change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
    rw [ss.2.1]
    refine ⟨?_, lo, hi, ldpView_of_atState cur ss ok.hRead_0⟩
    exact sourceOfRead ss ok.hRead_0 (by change (g[0] + 0#64).toNat % 8 = 0; simpa using al)
  · change atState a (b0_g_1 base g sp fl V lo hi lo' hi') sp fl V s at ss
    change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
    rw [ss.2.1]
    refine ⟨?_, lo', hi', ldpView_of_atState cur ss ok.hRead_1⟩
    apply sourceOfRead ss ok.hRead_1
    have x : (b0_g_1 base g sp fl V lo hi lo' hi')[0] = g[0] := by simp [b0_g_1, Vector.setIfInBounds]
    change ((b0_g_1 base g sp fl V lo hi lo' hi')[0] + 16#64).toNat % 8 = 0
    rw [x]
    change (g[0] + 16#64).toNat % 8 = 0
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
    omega

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

structure ImageAt (sec : Nat → Prop) (addr : Nat → BitVec 64) (count : Nat) (s : State) : Prop where
  tables : TablesPublic (fun p => ¬ sec p) s
  image : ∀ k < count, ∃ c pa upd, cfgAt s (addr k) = some c ∧ c.regime = .Regime_EL20 ∧
    okResult (translate c (memOf s) fetchAccess (addr k)) = some (pa, upd) ∧
    ∀ i < 4, ¬ sec (pa + i)

theorem ImageAt.transport {sec : Nat → Prop} {addr : Nat → BitVec 64} {count : Nat} {s t : State}
    (h : ImageAt sec addr count s) (w : Walks s t) : ImageAt sec addr count t := by
  induction w with
  | refl => exact h
  | @snoc b d front hop ih =>
    constructor
    · intro va c acc hc p hp i hi
      rw [hop.2] at hc
      rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken hop.1 hc acc] at hp
      exact ih.tables va c acc hc p hp i hi
    · intro k hk
      obtain ⟨c, pa, upd, cfg, reg, ok, pub⟩ := ih.image k hk
      have succ := IsaWitness.Release.Export.SvebCycleTaken.fetch_ok_step c (memOf b) (memOf d) (addr k)
        (hop.1.2.2.1 _ _ fetchAccess cfg) (Option.isSome_iff_exists.mpr ⟨_, ok⟩)
      obtain ⟨⟨p, u⟩, ok'⟩ := Option.isSome_iff_exists.mp succ
      have eq := CertiFFI.Card.Rules.Release.TwoRun.okResult_pa_eq_of_taken2
        (IsaWitness.Release.Export.S3RebuildMem.takenInv_refl b) hop.1 cfg cfg ok ok'
      exact ⟨c, p, u, (hop.2 _).trans cfg, reg, ok', eq.symm ▸ pub⟩

theorem physicalOfImageAt {sec : Nat → Prop} {addr : Nat → BitVec 64} {count : Nat} {s : State} {r0 : Regs}
    {k : Nat} (hk : k < count) (pc : s.regs._PC = addr k)
    (h : ImageAt sec addr count s) (walk : WalkBaseM r0 s)
    (ic : featureAt s.regs .FEAT_PMUv3_ICNTR = false)
    (gcs : featureAt s.regs .FEAT_GCS = false)
    (enc : s.regs.«__ThisInstrEnc» ≠ .__T16) (zero : s.regs.PSTATE.BTYPE = 0#2) :
    Physical sec r0 s := by
  obtain ⟨c, pa, upd, cfg, reg, ok, pub⟩ := h.image k hk
  refine ⟨walk, ic, gcs, enc, ?_, ?_, ?_, zero⟩
  · intro va cf acc hc
    rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at hc
    exact h.tables va cf acc hc
  · rw [pc]
    intro cf p u hc ho
    rw [cfg] at hc
    cases hc
    rw [ok] at ho
    cases ho
    exact pub
  · rw [pc]
    intro cf hc
    rw [cfg] at hc
    cases hc
    exact reg

abbrev PublicImage (sec : Nat → Prop) (base : BitVec 64) :=
  ImageAt sec (pcAt base) 8

theorem physicalOfImage {sec : Nat → Prop} {base : BitVec 64} {s : State} {r0 : Regs}
    {k : Nat} (hk : k < 8) (pc : s.regs._PC = pcAt base k)
    (h : PublicImage sec base s) (walk : WalkBaseM r0 s)
    (ic : featureAt s.regs .FEAT_PMUv3_ICNTR = false)
    (gcs : featureAt s.regs .FEAT_GCS = false)
    (enc : s.regs.«__ThisInstrEnc» ≠ .__T16) (zero : s.regs.PSTATE.BTYPE = 0#2) :
    Physical sec r0 s := by
  exact physicalOfImageAt hk pc h walk ic gcs enc zero


end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
end
