/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.FetchWord
public import CertiFFI.Card.Rules.Release.TwoRun.CaughtBlockOk
public import CertiFFI.Card.Rules.Release.TwoRun.FetchReadyPre
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.SveV1.P.Decode
public import CertiFFI.Card.Rules.Release.Export.CT0AluCard
public import CertiFFI.Card.Bridge.Release.TwoRun.DecodeNoErrAlu
public import CertiFFI.Card.Rules.Release.TwoRun.DecodeNoErrRetK
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard

/-!
# `IsaWitness.Release.Export.CT0HundCard`: normal runs of the caught block's phases (D2122 T6 (2a))

Card-vocabulary pieces for `hund` (the caught block raises no `UndefLike` error from the CT0
pre-fetch label `q₀`). Each phase has a normal run, so the whole block has one
(`Release.TwoRun.caughtBlock_ok`), and a block with a normal run raises no error
(`Release.TwoRun.hund_of_ok`). The phases:
* `fetchPrefix_ok`: fetch address and fetch from a `FetchReady` state with code at the PC.
* `pmuEvent_ok`: any PMU event with `Debug.Off` and `Debug.UserCtx` (`pmu_quiet`).
* `userMid_ok`: the decode prelude, from a label whose states have `Off`, `UserCtx`, no emulator
  opcode, and are kept by the speculative PMU event and the prelude's bookkeeping (`midState`).
* `decodeExecute_ok`: `__DecodeExecute .__A64 w` runs normally from a debug-off state whose
  `__DecodeA64` does.
Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0HundCard
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Forms
set_option autoImplicit false

private theorem walkRegsEq_fetchInstrRegs_none (r : Regs) :
    WalkRegsEq r (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs r none) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := by
    intro h; subst h; exact absurd hreg (by decide)
  simp [IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, hne]

private theorem inScope_of_fetchInstrRegs_none [IsaWitness.ModelIface.Step.StepFacts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : Translate.InScope
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va acc c) :
    Translate.InScope s va acc c := by
  have hw := walkRegsEq_symm (walkRegsEq_fetchInstrRegs_none s.regs)
  have hs : SamePub (fun _ => True)
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } s :=
    samePub_of_sameNonReg ⟨hw, rfl⟩
  have hcfg : Translate.cfgAt s va =
      Translate.cfgAt
        { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va :=
    CertiFFI.Card.Rules.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed (walkRegsEqHDE_of_walkRegsEq
      (walkRegsEq_fetchInstrRegs_none s.regs)) va
  have hrv := fun {α : Type} {m : SailM α} (hm : WalkCongr m) => runVal_eq_of_walkCongr hm hs
  refine {
    cfg := hcfg.trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1Enabled c.regime
      acc.acctype)).symm.trans hI.s1on
    execEL0 := hI.execEL0
    aarch64 := hI.aarch64
    aa64el0 := hI.aa64el0
    noA32 := hI.noA32
    curSS := (hrv (WalkCongrLeaf.ArmFull.Functions.CurrentSecurityState ())).symm.trans hI.curSS
    noSPE := hI.noSPE
    debugQuiet := by
      have hg := hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ())
      have hh := hrv (WalkCongrLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())
      rw [← hg, ← hh]; exact hI.debugQuiet
    descMem := hI.descMem
  }

private theorem codeAtPC_fetchAddr {s : State} {pc : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    (h : CodeAtPC s pc b0 b1 b2 b3) :
    CodeAtPC { s with regs := fetchAddrSet s.regs } pc b0 b1 b2 b3 := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hr : ∀ va, Translate.el0ReadByte? { s with regs := fetchAddrSet s.regs } va =
      Translate.el0ReadByte? s va := fun va => by
    unfold Translate.el0ReadByte?
    rw [CertiFFI.Card.Rules.Release.TwoRun.FetchPre.cfgAt_fetchAddr]; rfl
  have hf : ∀ va, Translate.el0FetchPA? { s with regs := fetchAddrSet s.regs } va =
      Translate.el0FetchPA? s va := fun va => by
    unfold Translate.el0FetchPA?
    rw [CertiFFI.Card.Rules.Release.TwoRun.FetchPre.cfgAt_fetchAddr]; rfl
  obtain ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩ := h
  exact ⟨(hr _).trans r0, (hr _).trans r1, (hr _).trans r2, (hr _).trans r3,
    (hf _) ▸ f0, (hf _) ▸ f1, (hf _) ▸ f2, (hf _) ▸ f3⟩

/-- **(2a) fetch phase.** From a fetch-ready state with code at the PC, the fetch address and
the fetch run normally. -/
theorem fetchPrefix_ok {pubMem : Nat → Prop} {t : State} {b0 b1 b2 b3 : BitVec 8}
    (hr : IsaWitness.Release.TwoRun.FetchReady pubMem t)
    (hc : CodeAtPC t t.regs._PC b0 b1 b2 b3) :
    ∃ f u, (userFetchAddr >>= fun pc =>
      (__FetchInstr pc : SailM (__InstrEnc × BitVec 32))) t = .ok f u := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have ha := userFetchAddr_run' (hF := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch) t
    hr.a64
  have hr1 := CertiFFI.Card.Rules.Release.TwoRun.FetchPre.fetchReady_fetchAddrSet hr
  have hc1 := codeAtPC_fetchAddr hc
  obtain ⟨acc, c, -, -, hacc, -, -, hin, -⟩ := hr1.inScope
  have hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF
      { t with regs := fetchAddrSet t.regs } :=
    ⟨hr1.el0, hr1.a64, hr1.legal, hr1.aligned, hr1.ssOff, acc, c, hacc,
      inScope_of_fetchInstrRegs_none hin⟩
  obtain ⟨u, hu⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (self := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch) _ hsc _ (fetchWord_of_code hc1)
  refine ⟨(.__A64, codeWord b0 b1 b2 b3), u, ?_⟩
  simp only [bind, EStateM.bind, ha]
  exact hu

/-- **(2a) PMU events.** With debug off at a user state, a PMU event runs normally. -/
theorem pmuEvent_ok (ev : BitVec 16) {u : State} (off : Debug.Off u) (user : Debug.UserCtx u) :
    ∃ u', (PMUEvent ev : SailM Unit) u = .ok () u' := by
  obtain ⟨u', h, -⟩ := IsaWitness.Std.Debug.Off.pmu_quiet u off user ev
  exact ⟨u', h⟩

/-- **(2a) SPE prelude.** With debug off, `SPEPreExecution` runs normally. -/
theorem spePre_ok {u : State} (off : Debug.Off u) :
    ∃ u', (SPEPreExecution () : SailM Unit) u = .ok () u' := by
  obtain ⟨u', h, -⟩ := IsaWitness.Std.Debug.Off.spePre_quiet u off
  exact ⟨u', h⟩

/-- **(2a) decode prelude.** With no emulator opcode, `userMid` is the speculative PMU event
followed by `SPEPreExecution` at the prelude's bookkeeping state `midState`. -/
theorem userMid_eq (w : BitVec 32) {u : State}
    (h : Register.__emulator_termination_opcode.get u.regs = none) :
    userMid .__A64 w u = EStateM.bind (PMUEvent PMU_EVENT_INST_SPEC) (fun _ v =>
      SPEPreExecution () (midState w v (midCond v))) u := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
  exact userMid_run' w u h

/-- **(2a) decode and execute.** With debug off, a state whose `__DecodeA64` of `w` at its PC
runs normally runs `__DecodeExecute .__A64 w` the same way. -/
theorem decodeExecute_ok {real : Type} [SailReal real] [SailReal.Laws real] {w : BitVec 32}
    {s : State} (off : Debug.Off s)
    (hd : ∀ pc : Int, ∃ t, (__DecodeA64 (real := real) pc w : SailM Unit) s = .ok () t) :
    ∃ t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨t, ht⟩ := hd s.regs._PC.toNat
  refine ⟨t, ?_⟩
  rw [Decode.decodeExecute_eq_of_noSee w s off (by rw [ht]; trivial)]
  exact ht

/-! ### ALU words: `__DecodeExecute` runs normally from the word card's label

From an `AluStepInv I x.Rd` state with `SEE = -1` (the label of `CT0AluCard.aluWord_*`), each
ALU word with valid fields runs `__DecodeExecute` normally (`Release.TwoRun.DecodeNoErrAlu`). -/

theorem aluDecodeExecute_ok_add {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.AddSubShift.Fields) {s : State}
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hI : CT0AluCard.AluStepInv I x.Rd) (hs : I s) (hsee : Register.SEE.get s.regs = -1) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Add.data.encode x) :
      SailM Unit) s = .ok () t :=
  decodeExecute_ok (hI.toInt.off s hs) fun pc =>
    IsaWitness.Release.TwoRun.addShift_decode_ok x hx pc (hI.toInt.ready (by decide) rfl hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype (hI.btype s hs))

theorem aluDecodeExecute_ok_sub {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.AddSubShift.Fields) {s : State}
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hI : CT0AluCard.AluStepInv I x.Rd) (hs : I s) (hsee : Register.SEE.get s.regs = -1) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.AddSubShift.Sub.data.encode x) :
      SailM Unit) s = .ok () t :=
  decodeExecute_ok (hI.toInt.off s hs) fun pc =>
    IsaWitness.Release.TwoRun.subShift_decode_ok x hx pc (hI.toInt.ready (by decide) rfl hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype (hI.btype s hs))

theorem aluDecodeExecute_ok_and {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.LogicalShift.And.Fields) {s : State}
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) = false)
    (hI : CT0AluCard.AluStepInv I x.Rd) (hs : I s) (hsee : Register.SEE.get s.regs = -1) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.And.data.encode x) :
      SailM Unit) s = .ok () t :=
  decodeExecute_ok (hI.toInt.off s hs) fun pc =>
    IsaWitness.Release.TwoRun.andShift_decode_ok x hx pc (hI.toInt.ready (by decide) rfl hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype (hI.btype s hs))

theorem aluDecodeExecute_ok_bic {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.LogicalShift.Bic.Fields) {s : State}
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) = false)
    (hI : CT0AluCard.AluStepInv I x.Rd) (hs : I s) (hsee : Register.SEE.get s.regs = -1) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Bic.data.encode x) :
      SailM Unit) s = .ok () t :=
  decodeExecute_ok (hI.toInt.off s hs) fun pc =>
    IsaWitness.Release.TwoRun.bicShift_decode_ok x hx pc (hI.toInt.ready (by decide) rfl hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype (hI.btype s hs))

theorem aluDecodeExecute_ok_orn {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.LogicalShift.Orn.Fields) {s : State}
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) = false)
    (hI : CT0AluCard.AluStepInv I x.Rd) (hs : I s) (hsee : Register.SEE.get s.regs = -1) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orn.data.encode x) :
      SailM Unit) s = .ok () t :=
  decodeExecute_ok (hI.toInt.off s hs) fun pc =>
    IsaWitness.Release.TwoRun.ornShift_decode_ok x hx pc (hI.toInt.ready (by decide) rfl hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype (hI.btype s hs))

theorem aluDecodeExecute_ok_orr {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.LogicalShift.Orr.Fields) {s : State}
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) = false)
    (hI : CT0AluCard.AluStepInv I x.Rd) (hs : I s) (hsee : Register.SEE.get s.regs = -1) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.LogicalShift.Orr.data.encode x) :
      SailM Unit) s = .ok () t :=
  decodeExecute_ok (hI.toInt.off s hs) fun pc =>
    IsaWitness.Release.TwoRun.orrShift_decode_ok x hx pc (hI.toInt.ready (by decide) rfl hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype (hI.btype s hs))

theorem aluDecodeExecute_ok_ubfm {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.MaskImmediate.Fields) {s : State}
    (hw : Impl.Forms.Bitfield.wrongFields x = false)
    (hm : (Impl.Forms.Bitfield.masks x).isSome = true)
    (hI : CT0AluCard.AluStepInv I x.Rd) (hs : I s) (hsee : Register.SEE.get s.regs = -1) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.Bitfield.Ubfm.data.encode x) :
      SailM Unit) s = .ok () t :=
  decodeExecute_ok (hI.toInt.off s hs) fun pc =>
    IsaWitness.Release.TwoRun.ubfm_decode_ok x hw hm pc (hI.toInt.ready (by decide) rfl hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype (hI.btype s hs))

/-! ### RET and LDP words -/

/-- From a `RetStepInvF` state with `SEE = -1`, `BTYPE = 0` and no GCS, `RET` runs
`__DecodeExecute` normally (`Release.TwoRun.ret_decode_ok_ready`). -/
theorem retDecodeExecute_ok {real : Type} [SailReal real] [SailReal.Laws real]
    {I : State → Prop} (x : Impl.Forms.Branch.RET.Fields) {s : State}
    (hI : CT0RetCard.RetStepInvF I) (hs : I s) (hsee : Register.SEE.get s.regs = -1)
    (hbt : s.regs.PSTATE.BTYPE = 0#2) (hg : featureAt s.regs .FEAT_GCS = false) :
    ∃ t, (__DecodeExecute (real := real) .__A64 (Impl.Forms.Branch.RET.data.encode x) :
      SailM Unit) s = .ok () t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hI' : CertiFFI.Card.Rules.Release.TwoRun.RetBrbeF.RetStepInvF I := hI
  exact decodeExecute_ok (hI'.ready s hs).off fun pc =>
    CertiFFI.Card.Rules.Release.TwoRun.ret_decode_ok_ready x pc (hI'.userReady hs hsee)
      (IsaWitness.Release.TwoRun.btiFault_of_btype hbt) (hI'.ready s hs) hg

/-- From an `LDP` word's read facts (the label of `CT0LdpCard.ldpWord_card`), a `UserReady`
debug-off state with `BTYPE = 0` runs `__DecodeExecute` normally (backed, aligned reads:
`Release.TwoRun.LdpDecodeOk.ldp_decode_ok`). -/
theorem ldpDecodeExecute_ok {real : Type} [SailReal real] [SailReal.Laws real]
    {pubMem : Nat → Prop} (w : BitVec 32) (x : Impl.Forms.LoadStore.LdpOffset.Fields)
    {s : State} (hx : CT0LdpCard.LdpEnc w x) (hL : CT0LdpCard.LdpReadFacts pubMem x s)
    (hu : UserReady Impl.Forms.LoadStore.LdpOffset.form s) (hbt : s.regs.PSTATE.BTYPE = 0#2)
    (off : Debug.Off s) :
    ∃ t, (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () t := by
  obtain ⟨rfl, -, hsf, hne, hRn31, -, -⟩ := hx
  exact decodeExecute_ok off fun pc =>
    CertiFFI.Card.Rules.Release.TwoRun.LdpDecodeOk.ldp_decode_ok x hsf hne hRn31 pc hu
      (IsaWitness.Release.TwoRun.btiFault_of_btype hbt _ rfl) hL.2.2.2.1
      (CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.ldpReadFacts_hcall hL)

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0HundCard
