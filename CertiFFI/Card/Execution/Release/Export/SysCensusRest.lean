/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.Memory.Internal.MpamEL0
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import CertiFFI.Card.Execution.Release.Export.FaultCases
public import IsaWitness.Release.Export.ErrorCallScope
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5CP4
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.BtiCallProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.SysAccessProjection

/-! # User D1184 (`SysCensusRest`, Row 336): reached `systemSys` `ExactFormExit` via census -/

open IsaWitness.Release.Export.Faults (ErrorCallQ FaultArg FaultOrder)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Cycle.Proof.User.Faults
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Forms IsaWitness.Forms.System.Missing11
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects CertiFFI.Card.Execution.Proof.Faults IsaWitness.Cycle.Proof.User.Syndrome CertiFFI.Card.Execution.Proof.Syndrome
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SysCensusRest
set_option autoImplicit false

/-- The 6 system forms using `Call.sys` / `Call.sysInstr128` (`MRS`, `MSR` reg, `MSR` imm,
`SYS`, `SYSL`, `SYSP`). -/
def systemSys : List Form :=
  [Mrs.form, Msr.form, MsrImmediate.form, Sys.form, Sysl.form, Sysp.form]

private theorem faultOrder_eodW (b : Bool) {p : Prog} (h : FaultOrder p) :
    FaultOrder (EodCases.eodW b p) := by
  cases b
  · exact h
  · exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test
      (IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => h)) h

private theorem faultOrder_eodCases {F : Type} (body : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b x, FaultOrder (body b x)) :
    ∀ cs ∈ EodCases.cases body see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact IsaWitness.Release.Export.Faults.FaultOrder.decode see ks (h false x)
  · exact IsaWitness.Release.Export.Faults.FaultOrder.decode see ks (h true x)

private theorem lastSys {α : Type} {c : State → Call α}
    (ht : ∀ s, PartTakenTerm (c s)) (ha : ∀ s, FaultArg s (c s)) :
    FaultOrder (.call c fun _ => .done) :=
  ⟨Or.inr ⟨ht, fun _ => ⟨Prog.Calls.done, Prog.Raises.done⟩⟩,
    fun _ => And.intro (fun s _ => ha s) (fun _ => trivial)⟩

private theorem orderWrite (field : PSTATEField) (operand : BitVec 4) :
    FaultOrder (MsrImmediate.writePState field operand) :=
  lastSys (fun _ => trivial) (fun _ => trivial)

private theorem orderDaif (field : PSTATEField) (operand : BitVec 4) :
    FaultOrder (MsrImmediate.daif field operand) := by
  have base := orderWrite field operand
  have trap (el : BitVec 2) :
      FaultOrder (MsrImmediate.trapThen el (MsrImmediate.writePState field operand)) :=
    IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) (fun _ => base)
  have allTraps : FaultOrder (MsrImmediate.daifTrap field operand) := by
    unfold MsrImmediate.daifTrap
    apply Forms.Impl.SimdControlFacts.askEL2 IsaWitness.Release.Export.Faults.FaultOrder.closed
    intro enabled
    cases enabled
    · exact trap EL1
    · exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test (trap EL2) (trap EL1)
  unfold MsrImmediate.daif
  apply Forms.Impl.SimdControlFacts.askHost IsaWitness.Release.Export.Faults.FaultOrder.closed
  intro host
  cases host
  · exact IsaWitness.Release.Export.Faults.FaultOrder.closed.test allTraps base
  · exact allTraps

private theorem orderSelected (op2 : BitVec 3) (crm : BitVec 4) :
    FaultOrder (MsrImmediate.selected op2 crm) := by
  have gated (feat : Feature) (f : PSTATEField) :
      FaultOrder (MsrImmediate.featureGate feat f crm) :=
    IsaWitness.Release.Export.Faults.FaultOrder.closed.test (orderWrite _ _) IsaWitness.Release.Export.Faults.FaultOrder.fail
  have hcases : op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3 ∨ op2 = 3#3 ∨
      op2 = 4#3 ∨ op2 = 5#3 ∨ op2 = 6#3 ∨ op2 = 7#3 := by
    bv_omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [MsrImmediate.selected] <;>
    repeat' first | exact gated _ _ | exact IsaWitness.Release.Export.Faults.FaultOrder.fail | exact orderDaif _ _ | split

private theorem orderContinuation (op1 op2 : BitVec 3) (crm : BitVec 4) :
    FaultOrder (MsrImmediate.continuation op1 op2 crm) := by
  unfold MsrImmediate.continuation
  apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bump
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.closed.bump (orderSelected _ _)
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail

private theorem orderMsrImm (b : Bool) (x : MsrImmediate.Fields) :
    FaultOrder (MsrImmediate.body b x) := by
  unfold MsrImmediate.body
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · have base : FaultOrder (MsrImmediate.complete x) :=
      IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial)
        (fun _ => orderContinuation _ _ _)
    exact faultOrder_eodW b base

private theorem orderSysSeq (c1 c2 : Call Unit)
    (nt1 : ¬ PartTakenTerm c1) (fa1 : ∀ s, FaultArg s c1) (fa2 : ∀ s, FaultArg s c2)
    (h2 : ¬ PartTakenTerm c2 ∨ PartTakenTerm c2) :
    FaultOrder (sysSeq c1 c2) := by
  unfold sysSeq
  refine IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ => nt1) fa1 fun _ => ?_
  rcases h2 with nt2 | t2
  · exact IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ => nt2) fa2 fun _ => IsaWitness.Release.Export.Faults.FaultOrder.done
  · exact lastSys (fun _ => t2) fa2

private theorem orderMrs (b : Bool) (x : Mrs.Fields) : FaultOrder (Mrs.body b x) :=
  faultOrder_eodW b (orderSysSeq _ _ (fun h => h) (fun _ => trivial) (fun _ => trivial)
    (Or.inr trivial))

private theorem orderMsr (b : Bool) (x : Msr.Fields) : FaultOrder (Msr.body b x) :=
  faultOrder_eodW b (orderSysSeq _ _ (fun h => h) (fun _ => trivial) (fun _ => trivial)
    (Or.inr trivial))

private theorem orderSys (b : Bool) (x : Sys.Fields) : FaultOrder (Sys.body b x) :=
  faultOrder_eodW b (orderSysSeq _ _ (fun h => h) (fun _ => trivial) (fun _ => trivial)
    (Or.inl (fun h => h)))

private theorem orderSysl (b : Bool) (x : Sysl.Fields) : FaultOrder (Sysl.body b x) :=
  faultOrder_eodW b (orderSysSeq _ _ (fun h => h) (fun _ => trivial) (fun _ => trivial)
    (Or.inl (fun h => h)))

private theorem orderSysp (b : Bool) (x : Sysp.Fields) : FaultOrder (Sysp.body b x) := by
  unfold Sysp.body
  refine IsaWitness.Release.Export.Faults.FaultOrder.closed.test (faultOrder_eodW b ?_) (faultOrder_eodW b IsaWitness.Release.Export.Faults.FaultOrder.fail)
  split
  · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
  · exact orderSysSeq _ _ (fun h => h) (fun _ => trivial) (fun _ => trivial)
      (Or.inl (fun h => h))

/-- Every `.systemAccessTrap` in `systemSys` targets EL1 or EL2 (never EL3). -/
def NonEl3Trap : ∀ {α : Type}, State → Call α → Prop
  | _, _, .exc (.systemAccessTrap el _) => el ≠ 3#2
  | _, _, _ => True

private theorem nonEl3_controlClosed :
    Forms.Impl.SimdControlFacts.ControlClosed (fun p => ∀ G, p.CallArgs @NonEl3Trap G) where
  test h g _ := And.intro (h _) (g _)
  bump h _ := h _

private theorem nonEl3_eodW (b : Bool) {p : Prog} (h : ∀ G, p.CallArgs @NonEl3Trap G) :
    ∀ G, (EodCases.eodW b p).CallArgs @NonEl3Trap G := by
  cases b
  · exact h
  · intro G
    exact And.intro (And.intro (fun _ _ => trivial) (fun _ => h _)) (h _)

private theorem nonEl3_eodCases {F : Type} (body : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b x G, (body b x).CallArgs @NonEl3Trap G) :
    ∀ cs ∈ EodCases.cases body see ks,
      ∀ (real : Type) [SailReal real] x, (cs.prog real x).CallArgs @NonEl3Trap (fun _ => True) := by
  intro cs hc real _ x
  simp only [EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (nonEl3_controlClosed.bumps ks (h false x)) _
  · exact (nonEl3_controlClosed.bumps ks (h true x)) _

private theorem nonEl3_msrImm (b : Bool) (x : MsrImmediate.Fields) :
    ∀ G, (MsrImmediate.body b x).CallArgs @NonEl3Trap G := by
  have hWrite (f : PSTATEField) (op : BitVec 4) :
      ∀ G, (MsrImmediate.writePState f op).CallArgs @NonEl3Trap G :=
    fun _ => And.intro (fun _ _ => trivial) (fun _ => trivial)
  have hDaif (f : PSTATEField) (op : BitVec 4) :
      ∀ G, (MsrImmediate.daif f op).CallArgs @NonEl3Trap G := by
    have trap (el : BitVec 2) (hne : el ≠ 3#2) :
        ∀ G, (MsrImmediate.trapThen el (MsrImmediate.writePState f op)).CallArgs @NonEl3Trap G :=
      fun _ => And.intro (fun _ _ => hne) (fun _ => hWrite f op _)
    have allTraps : ∀ G, (MsrImmediate.daifTrap f op).CallArgs @NonEl3Trap G := by
      unfold MsrImmediate.daifTrap
      apply Forms.Impl.SimdControlFacts.askEL2 nonEl3_controlClosed
      intro enabled
      cases enabled
      · exact trap EL1 (by decide)
      · exact nonEl3_controlClosed.test (trap EL2 (by decide)) (trap EL1 (by decide))
    unfold MsrImmediate.daif
    apply Forms.Impl.SimdControlFacts.askHost nonEl3_controlClosed
    intro host
    cases host
    · exact nonEl3_controlClosed.test allTraps (hWrite f op)
    · exact allTraps
  have hSel (op2 : BitVec 3) (crm : BitVec 4) :
      ∀ G, (MsrImmediate.selected op2 crm).CallArgs @NonEl3Trap G := by
    have gated (feat : Feature) (f : PSTATEField) :
        ∀ G, (MsrImmediate.featureGate feat f crm).CallArgs @NonEl3Trap G :=
      nonEl3_controlClosed.test (hWrite f crm) (fun _ => trivial)
    have hcases : op2 = 0#3 ∨ op2 = 1#3 ∨ op2 = 2#3 ∨ op2 = 3#3 ∨
        op2 = 4#3 ∨ op2 = 5#3 ∨ op2 = 6#3 ∨ op2 = 7#3 := by
      bv_omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [MsrImmediate.selected] <;>
      repeat' first | exact gated _ _ | exact (fun _ => trivial) | exact hDaif _ _ | split
  unfold MsrImmediate.body
  split
  · exact fun _ => trivial
  · refine nonEl3_eodW b (fun _ => And.intro (fun _ _ => trivial) (fun _ => ?_))
    unfold MsrImmediate.continuation
    refine nonEl3_controlClosed.bump ?_ _
    split
    · exact nonEl3_controlClosed.bump (hSel _ _)
    · exact fun _ => trivial

private theorem fullInstance_data_eq {f : Form} (d : FormData f)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    (h : fullInstance.data f = some d) :
    fullInventory f = some (fullInstance.valid f d h).toWitness := by
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
  split
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans h)
    rfl
  · rename_i hd
    rw [h] at hd
    cases hd

/-- All 6 `systemSys` forms in `fullInventory` satisfy `FaultOrder`, `NonEl3Trap`, and only
invoke `[.branchTargetException, .sys, .sysInstr128, .systemAccessTrap]`. -/
theorem systemSys_order [IsaWitness.ModelIface.ModelFacts.ForArch]
    {f : Form} {w : FormWitness f} (mem : f ∈ systemSys)
    (canon : fullInventory f = some w) :
    (∀ k ∈ w.effects.calls,
      k ∈ [CallKind.branchTargetException, .sys, .sysInstr128, .systemAccessTrap]) ∧
    (∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)) ∧
    (∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x,
      (cs.prog real x).CallArgs @NonEl3Trap (fun _ => True)) := by
  have hNonSys : ∀ (b : Bool) (c1 c2 : Call Unit),
      (∀ s, NonEl3Trap s c1) → (∀ s, NonEl3Trap s c2) →
      ∀ G, (EodCases.eodW b (sysSeq c1 c2)).CallArgs @NonEl3Trap G := fun b c1 c2 h1 h2 =>
    nonEl3_eodW b (fun _ => And.intro (fun s _ => h1 s)
      (fun _ => And.intro (fun s _ => h2 s) (fun _ => trivial)))
  simp only [systemSys, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Mrs.data rfl).symm.trans canon)
    exact ⟨by decide, faultOrder_eodCases Mrs.body Mrs.form.seeIndex [] orderMrs,
      nonEl3_eodCases Mrs.body Mrs.form.seeIndex [] fun b _ =>
        hNonSys b _ _ (fun _ => trivial) (fun _ => trivial)⟩
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Msr.data rfl).symm.trans canon)
    exact ⟨by decide, faultOrder_eodCases Msr.body Msr.form.seeIndex [] orderMsr,
      nonEl3_eodCases Msr.body Msr.form.seeIndex [] fun b _ =>
        hNonSys b _ _ (fun _ => trivial) (fun _ => trivial)⟩
  · obtain rfl := Option.some.inj ((fullInstance_data_eq MsrImmediate.data rfl).symm.trans canon)
    exact ⟨by decide,
      faultOrder_eodCases MsrImmediate.body MsrImmediate.form.seeIndex [] orderMsrImm,
      nonEl3_eodCases MsrImmediate.body MsrImmediate.form.seeIndex [] nonEl3_msrImm⟩
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Sys.data rfl).symm.trans canon)
    exact ⟨by decide, faultOrder_eodCases Sys.body Sys.form.seeIndex [] orderSys,
      nonEl3_eodCases Sys.body Sys.form.seeIndex [] fun b _ =>
        hNonSys b _ _ (fun _ => trivial) (fun _ => trivial)⟩
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Sysl.data rfl).symm.trans canon)
    exact ⟨by decide, faultOrder_eodCases Sysl.body Sysl.form.seeIndex [] orderSysl,
      nonEl3_eodCases Sysl.body Sysl.form.seeIndex [] fun b _ =>
        hNonSys b _ _ (fun _ => trivial) (fun _ => trivial)⟩
  · obtain rfl := Option.some.inj ((fullInstance_data_eq Sysp.data rfl).symm.trans canon)
    refine ⟨by decide, faultOrder_eodCases Sysp.body Sysp.form.seeIndex [] orderSysp,
      nonEl3_eodCases Sysp.body Sysp.form.seeIndex [] fun b x => ?_⟩
    unfold Sysp.body
    refine nonEl3_controlClosed.test (nonEl3_eodW b ?_)
      (nonEl3_eodW b (fun _ => trivial))
    split
    · exact fun _ => trivial
    · exact fun _ => And.intro (fun _ _ => trivial)
        (fun _ => And.intro (fun _ _ => trivial) (fun _ => trivial))

private theorem el2Enabled_of_el2At [IsaWitness.ModelIface.ModelFacts.ForArch]
    {v : State} (h32 : IsaWitness.Std.Regime.noAArch32Above v.regs)
    (h64 : featureAt v.regs .FEAT_AA64EL0 = true)
    (h : SimdAccess.el2At v.regs = true) :
    (IsaWitness.Std.Regime.el2Enabled v).1 = true := by
  have h1 := IsaWitness.Std.Mem.el2_run v.regs h32 h64 v rfl
  have h2 := IsaWitness.Std.Regime.el2Enabled_run v
  rw [h1] at h2
  exact (EStateM.Result.ok.inj h2).1.symm.trans h

private theorem btiAndTrap_errorCalls
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.UserBti.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    {W : Footprint} {sX : State} {α : Type} (a : Call α) (v : State)
    (hk : a.kind = .branchTargetException ∨ a.kind = .systemAccessTrap)
    (hi : ExecInvP W sX v) (ha : ErrorCallQ v a ∧ NonEl3Trap v a) :
    (¬ PartTakenTerm a →
      RunOK2 (ExecInvP W sX) (fun z => projRegs z = projRegs sX) (TakenRegs sX) (a.run v)) ∧
    (PartTakenTerm a →
      RunOK2 (fun _ => True) (fun z => projRegs z = projRegs sX) (TakenRegs sX) (a.run v)) := by
  have hscope := ha.1.scope
  cases a with
  | exc e =>
    cases e with
    | branchTargetException va =>
      exact ⟨fun _ => btiCall_projection hi va, fun h => absurd h (by simp [PartTakenTerm])⟩
    | systemAccessTrap el ec =>
      have hne3 : el ≠ 3#2 := ha.2
      have hsc : ExcCallPremise v (.systemAccessTrap el ec) ∨
          EL3TrapCallR v (.systemAccessTrap el ec) := by
        simpa [WithWriteV2, PartTakenQ] using hscope
      rcases hsc with h12 | h3
      · obtain ⟨hec, hroute⟩ := h12
        have hroute' : el = 1#2 ∨ (el = 2#2 ∧ (IsaWitness.Std.Regime.el2Enabled v).1 = true) :=
          hroute.imp_right fun ⟨h2, hel2⟩ =>
            ⟨h2, el2Enabled_of_el2At hi.1.1.1.1.1.user.noAArch32Above
              hi.1.1.1.1.1.user.aa64el0 hel2⟩
        have hrun := sysAccess_call_runOK2 (Is := ExecInvP W sX) hi.1.1.1
          (projRegs_of_execInvP hi) hroute' hec
        exact ⟨fun _ => hrun, fun h => absurd h (by simp [PartTakenTerm])⟩
      · rcases h3 with h3a | h3b
        · exact h3a.elim
        · exact absurd h3b.1 hne3
    | _ => simp [Call.kind, Exc.kind] at hk
  | mem op => cases op <;> simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | _ => simp [Call.kind] at hk

/-- **D1184 `SysCensusRest` (Row 336)**: every reached `systemSys` form (`MRS`, `MSR` reg,
`MSR` imm, `SYS`, `SYSL`, `SYSP`) satisfies projected `ExactFormExit` via per-call census
(`btiCall_projection`, `sysAccess_call_runOK2`, and the `[.sys, .sysInstr128]` `ErrorCalls`
dispatch) with no ESB or DC ZVA assumption. -/
theorem systemSys_exit
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.Step.UserBti.Facts]
    [IsaWitness.ModelIface.Step.UserSys.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [RestoreAlg.Facts] [RestoreCompose.Facts] [RestoreComposeMono.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s sF sX r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (H : S3HypFullG fullInventory inv s c acc)
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ systemSys)
    (sys : ErrorCalls @ErrorCallQ (censusWritesFp d.witness) [.sys, .sysInstr128] sX
      @PartTakenTerm) :
    ExactFormExit (cs.prog real d.fields) sX r := by
  have canon := H.invCanon _ _ d.inInv
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  have safe := hF.drawsSafe_s3_free inv s c acc H _ _ d.inInv real cs form.1 d.fields
  have frames := hF.framesOk_s3_free inv s c acc H _ _ d.inInv real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have allowed := cen.2.2.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1
  obtain ⟨kinds, hOrd, hNonEl3⟩ := systemSys_order mem canon
  have order := hOrd cs form.1 real d.fields
  have hq := ErrorOrder.quiet order.1 safe
  have init := (formGapCtx H reach form).2
  have args' := Prog.CallArgs.and scope (hNonEl3 cs form.1 real d.fields)
  have callsOK : ErrorCalls (fun {_} v a => ErrorCallQ v a ∧ NonEl3Trap v a) W
      d.witness.effects.calls sX @PartTakenTerm := by
    intro α a v hk hi ha
    have k := kinds _ hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with hb | hs | hp | ht
    · exact btiAndTrap_errorCalls a v (Or.inl hb) hi ha
    · exact sys a v (by rw [hs]; decide) hi ha.1
    · exact sys a v (by rw [hp]; decide) hi ha.1
    · exact btiAndTrap_errorCalls a v (Or.inr ht) hi ha
  have eq : projRegs r = projRegs sX := projRegs_of_execInvP init
  have hrun := faultRun hd init hq sets (d.witness.effects.calls_ok cs form.1 real d.fields)
    allowed safe frames args' callsOK
  have hrun' : RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r)
      (fun v => v.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady v ∧ projRegs v = projRegs r)
      ((cs.prog real d.fields).run r) := by
    rw [eq]
    exact hrun
  exact exactFormExit_of_runOK2P hrun'

end CertiFFI.Card.Execution.Release.Export.SysCensusRest
