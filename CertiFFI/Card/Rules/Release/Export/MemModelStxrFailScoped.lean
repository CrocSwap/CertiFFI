/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.MonitorWalkReady
public import IsaWitness.ModelIface.Step.Export.StxrFailWalkX
public import CertiFFI.Card.Rules.Std.MemModel.Bridge.Export.Concurrency
@[expose] public section
/-!
# O-StxrFail, scoped form (Lane CO; Doug go 20261216T214519)

The unconditional obligation `Bridge.StxrFailPathNoExplicitWrite` stays OPEN. This module proves
the SCOPED form `StxrFailPathNoExplicitWriteCT` (`stxrFailPathNoExplicitWriteCT`).

* Monitor check (`exclusivePass_noExplicitWrite`): under the CT scope, a successful
  `AArch64_ExclusiveMonitorsPass` logs no bridge explicit write. Composition of
  - the CT lane's `exclusivePass_noSve_ready` (no `isExplicitV3` access), and
  - `exclusivePass_noArchExtra` (no SME/DCZero/GCS write: the `armCls` vs `isExplicitV3` gap,
    `explicitWrite_cases`). It instantiates the CT lane's generic walk closure
    (`translateAddress_walkEventP`) with `WalkEventX` (`StxrFail.WalkEventX`).
* Register-only rest of the failure path: an event frame for each function
  (`StxrFail.Frames`, `source_projection_frame ... using eventsObs`), from every state and for
  every result, hence `NoExplicitWrite`.

Scope of the monitor-check part (stated in `exclusivePass_noArchExtra`): EL20 regime, no RME,
debug off (MDE = HDE = 0), AArch64 EL0, backed data memory, `.ok` result (and hence `.ok`
translation), model TLB off, access width 1..16, footprint invariant `ExecInvW`/`WriteFpOK`. The
model facts classes (`StepFacts`, ...) are instance arguments, as in the CT theorems.

Monitor model (reviewer-3, via boss): `ClearExclusiveByAddress` is a `Unit` stub in the model,
so nothing here, and no LL/SC statement of this lane, assumes that another agent's store clears
the local monitor. Whether an STXR fails is read from its log.
-/

open CertiFFI.Card.Execution.Std.Leak.TypedMem
namespace CertiFFI.Card.Rules.Release.Export.MemModelStxrFailScoped
set_option autoImplicit false
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.Leak

/-- A valued write with an SME, DCZero or GCS arch access kind: classified explicit by the bridge
(`armCls`) but not by the CT lane's `isExplicitV3`. -/
def IsArchExtraWrite : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memWrite _ _ _ (.AK_arch (.SAcc_SME _)) (some _) _ => True
  | .memWrite _ _ _ (.AK_arch (.SAcc_DCZero _)) (some _) _ => True
  | .memWrite _ _ _ (.AK_arch (.SAcc_GCS _)) (some _) _ => True
  | _ => False

/-- A bridge explicit write is a valued `memWrite` with an `isExplicitV3` kind, or an
SME/DCZero/GCS write. -/
theorem explicitWrite_cases (e : Sail.ConcurrencyInterfaceV1.Event) (h : IsExplicitWrite e) :
    dataVATraceV3 [e] ≠ [] ∨ IsArchExtraWrite e := by
  cases e with
  | memWrite pa sz va k v tag =>
    cases v with
    | none => exact h.elim
    | some x =>
      simp only [IsExplicitWrite] at h
      cases k with
      | AK_explicit _ => left; simp [dataVATraceV3, isExplicitV3]
      | AK_arch a =>
        cases a <;> first
          | (left; simp [dataVATraceV3, isExplicitV3]; done)
          | (right; simp only [IsArchExtraWrite]; done)
          | (exfalso; unfold Thread.armCls at h; simp at h)
      | _ => exfalso; unfold Thread.armCls at h; simp at h
  | _ => exact h.elim

/-- Unconditional form (any state): NOT proved here and stays OPEN. The scoped form is
`exclusivePass_noArchExtra` below. -/
def ExclusivePassNoArchExtra : Prop :=
  ∀ (va : BitVec 64) (n : Int) (s t : IsaWitness.Std.State) (b : Bool),
    AArch64_ExclusiveMonitorsPass va n s = .ok b t →
      ∀ e ∈ eventDelta s t, ¬ IsArchExtraWrite e

/-- **Scoped composition**: the CT lane's conclusion (`exclusivePass_noSve`:
`dataVATraceV3 (eventDelta s t) = []`) plus no SME/DCZero/GCS write in the same events gives no
bridge explicit write. -/
theorem exclusivePass_noExplicitWrite_of {s t : IsaWitness.Std.State}
    (hx : ∀ e ∈ eventDelta s t, ¬ IsArchExtraWrite e)
    (hct : dataVATraceV3 (eventDelta s t) = []) :
    ∀ e ∈ eventDelta s t, ¬ IsExplicitWrite e := by
  intro e he hw
  rcases explicitWrite_cases e hw with h | h
  · apply h
    unfold dataVATraceV3 at hct ⊢
    rw [List.filterMap_eq_nil_iff] at hct ⊢
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact hct _ he
  · exact hx e he h

section CTScope
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Std.Leak.TypedMem IsaWitness.Std.Mem.ExclusiveMonitor
variable
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [IsaWitness.ModelIface.Step.S3CallSub.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts]

/-- `archExtraWrite` is `IsArchExtraWrite` as a `Bool`. -/
theorem isArchExtraWrite_iff (e : Sail.ConcurrencyInterfaceV1.Event) :
    IsArchExtraWrite e ↔ Leak.archExtraWrite e = true := by
  cases e with
  | memWrite _ _ _ k v _ =>
    cases v with
    | none => cases k <;> simp [IsArchExtraWrite, Leak.archExtraWrite]
    | some _ =>
      cases k with
      | AK_arch a => cases a <;> simp [IsArchExtraWrite, Leak.archExtraWrite]
      | _ => simp [IsArchExtraWrite, Leak.archExtraWrite]
  | _ => simp [IsArchExtraWrite, Leak.archExtraWrite]

open IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor in
/-- **`ExclusivePassNoArchExtra`, scoped**: under the CT scope of `exclusivePass_noSve_ready`, a
successful `AArch64_ExclusiveMonitorsPass` logs no SME/DCZero/GCS write. Scope: `W`/`sX`
footprint invariant `ExecInvW`, `WriteFpOK`, AArch64 at EL0 (`nRW = 0`), data memory backed,
`MemPremises`, regime EL20 (`host`), access width 1..16; the walk scope (`TScope`: model TLB off,
no RME, debug off: MDE = HDE = 0) is read from `ExecInvW` by `readControls`. -/
theorem exclusivePass_noArchExtra {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
    {b : Bool}
    (hw : WriteFpOK W) (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) :
    ∀ e ∈ eventDelta s t, ¬ IsArchExtraWrite e := by
  have args := memExclusiveArgs_gap va n hw.2.1 ram mem inv
  have arg := args.2 (by
    change (n : Int) = 1 ∨ (n : Int) = 2 ∨ (n : Int) = 4 ∨ (n : Int) = 8 ∨ (n : Int) = 16
    unfold SizeOK at width; omega)
  obtain ⟨m, c, eq, bound, scope, memory, sec⟩ := arg
  have hmn : m = n := by omega
  subst m
  rw [Facts.exclusiveMonitorsPass_run, passMonitor] at hr
  have ctrl := readControls ram inv host
  obtain ⟨ad, u, -, hx, hk⟩ := monitorAddress_walkX
    (fun _ _ _ hu _ hrun => (walkEventsXOfRegs ctrl hu scope.el0 hrun).2) scope memory sec bound
    hr
  have htu : t.events = u.events := by
    cases hF : IsFault ad
    · simp only [hF, Bool.false_eq_true, ite_false] at hk
      have hk' : passAt ad u = .ok b t := hk
      rw [Facts.passAt_run] at hk'
      dsimp only at hk'
      split at hk' <;> (cases hk'; rfl)
    · simp only [hF, ite_true] at hk
      obtain ⟨_, u1, h1, -⟩ := bind_ok_elim hk
      exact (Leak.abort_noOk _ _ _ _ _ h1).elim
  intro e he hx'
  have he' : e ∈ eventDelta s u := by unfold eventDelta at he ⊢; rwa [htu] at he
  have := (hx e he').2
  rw [(isArchExtraWrite_iff e).1 hx'] at this
  exact Bool.noConfusion this

/-- **O-StxrFail monitor check, scoped (Doug D-go 20261216T214519)**: under the CT scope (see
`exclusivePass_noArchExtra`), a successful `AArch64_ExclusiveMonitorsPass` logs no bridge explicit
write (`IsExplicitWrite`, `armCls`), whatever its result `b`. Composes the CT lane's
`exclusivePass_noSve_ready` (no `isExplicitV3` access) with `exclusivePass_noArchExtra`. -/
theorem exclusivePass_noExplicitWrite {W : Footprint} {sX s t : State} {va : BitVec 64} {n : Nat}
    {b : Bool}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked sX)
    (mem : Mem.Store.MemPremises sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (width : SizeOK n) (hr : AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t) :
    ∀ e ∈ eventDelta s t, ¬ IsExplicitWrite e :=
  exclusivePass_noExplicitWrite_of (exclusivePass_noArchExtra hw ram mem inv host width hr)
    (exclusivePass_noSve_ready hw ha ram mem inv host width hr).2.2.2

/-! ## Scoped O-StxrFail obligation and its proof -/

open IsaWitness.Std.Kit.Core.ObservationFrame in
/-- An event frame gives `NoExplicitWrite`. -/
theorem noExplicitWrite_of_preserves {α : Type} {p : SailM α}
    (h : Preserves Leak.eventsObs p) : NoExplicitWrite p := by
  intro s e he
  have hs : (stateOf (p s)).events = s.events := h s
  have key : ∀ (a : Array Sail.ConcurrencyInterfaceV1.Event), e ∈ a.toList.drop a.size → False := by
    intro a h'
    rw [← Array.length_toList, List.drop_length] at h'
    exact List.not_mem_nil h'
  unfold newEvents at he
  revert he hs
  cases p s with
  | ok _ t => intro he hs; simp only [finSt, stateOf] at he hs; rw [hs] at he; exact (key _ he).elim
  | error _ t =>
    intro he hs; simp only [finSt, stateOf] at he hs; rw [hs] at he; exact (key _ he).elim

/-- **O-StxrFail, scoped form (Doug, 20261216T214519)**: as `Bridge.StxrFailPathNoExplicitWrite`,
except that the monitor check is covered only for SUCCESSFUL runs (`.ok b t`) from states in the
CT scope (`exclusivePass_noArchExtra`: EL20 regime, no RME, debug off (MDE = HDE = 0), AArch64
EL0, data memory backed, `.ok` translation, model TLB off, access width 1..16, footprint invariant
`ExecInvW`). Every other component is unconditional, as in the unscoped obligation. -/
def StxrFailPathNoExplicitWriteCT : Prop :=
  (∀ (W : Footprint) (sX s t : IsaWitness.Std.State) (va : BitVec 64) (n : Nat) (b : Bool),
    WriteFpOK W → sX.regs.PSTATE.nRW = 0#1 → DataMemoryBacked sX → Mem.Store.MemPremises sX →
    ExecInvW W sX s → Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20 →
    SizeOK n → AArch64_ExclusiveMonitorsPass va (n : Int) s = .ok b t →
    ∀ e ∈ eventDelta s t, ¬ IsExplicitWrite e) ∧
  (∀ address : BitVec 64, NoExplicitWrite (SPESetDataVirtualAddress address)) ∧
  NoExplicitWrite (readReg ArmFull.Register.SPESampleInFlight) ∧
  (∀ (n : Int) (width : Nat), NoExplicitWrite (X_read n width)) ∧
  (∀ (n : Int) (width : Nat) (v : BitVec width), NoExplicitWrite (X_set n width v)) ∧
  NoExplicitWrite (SP_read ()) ∧ NoExplicitWrite (CheckSPAlignment ()) ∧
  (∀ (memop : MemOp) (acqrel tagchecked : Bool),
    NoExplicitWrite (CreateAccDescExLDST memop acqrel tagchecked)) ∧
  (∀ acctype : AccessType, NoExplicitWrite (BigEndian acctype)) ∧
  (∀ n : Nat, NoExplicitWrite (__UNKNOWN_bits n)) ∧
  (∀ n : Nat, NoExplicitWrite (Sail.ConcurrencyInterfaceV1.PreSail.occLabel n : SailM _)) ∧
  (∀ (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) (n : Nat),
    NoExplicitWrite (Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at l n : SailM _)) ∧
  (∀ (b : Bool) (msg : String), NoExplicitWrite (ArmFull.assert b msg))

open IsaWitness.Std.Leak IsaWitness.Std.Kit.Core.ObservationFrame in
/-- **The scoped O-StxrFail obligation holds.** -/
theorem stxrFailPathNoExplicitWriteCT : StxrFailPathNoExplicitWriteCT := by
  refine ⟨fun _ _ _ _ _ _ _ hw ha ram mem inv host width hr =>
      exclusivePass_noExplicitWrite hw ha ram mem inv host width hr,
    fun a => noExplicitWrite_of_preserves (WalkEvents.ArmFull.Functions.SPESetDataVirtualAddress a),
    noExplicitWrite_of_preserves (fun _ => rfl),
    fun n w => noExplicitWrite_of_preserves (WalkEvents.ArmFull.Functions.X_read n w),
    fun n w v => noExplicitWrite_of_preserves (WalkEvents.ArmFull.Functions.X_set n w v),
    noExplicitWrite_of_preserves (WalkEvents.ArmFull.Functions.SP_read ()),
    noExplicitWrite_of_preserves (WalkEvents.ArmFull.Functions.CheckSPAlignment ()),
    fun m a t => noExplicitWrite_of_preserves
      (WalkEvents.ArmFull.Functions.CreateAccDescExLDST m a t),
    fun k => noExplicitWrite_of_preserves (WalkEvents.ArmFull.Functions.BigEndian k),
    fun n => noExplicitWrite_of_preserves (WalkEvents.ArmFull.Functions.__UNKNOWN_bits n),
    fun n => noExplicitWrite_of_preserves (occLabel_events n),
    fun l n => noExplicitWrite_of_preserves ?_,
    fun b m => noExplicitWrite_of_preserves (assert_events b m)⟩
  · intro s
    rfl

open IsaWitness.ModelIface.Step.S3DcVa in
/-- **Instruction-level scoped O-StxrFail (burn-5 r7 R7-1, r8 R8-1).** A successful run of the
STORE form of `execute_aarch64_instrs_memory_exclusive_single` (STXR/STLXR/STXP/STLXP, data size
8..64) from a CT-scope state `st` IS its prelude `stxrPre` (to `u`, returning `p`), then the
monitor check on `p.1` (returning `b`, to `v`), then `stxrTail` with `b`. These are deterministic,
so `b` is THIS run's monitor outcome. If `b = false` (failed store-exclusive), the run's events
contain no bridge explicit write. Derived from the model code (`StxrFail.stxr_store_split`), not
from a list of functions. -/
theorem stxr_fail_noExplicitWrite {W : Footprint} {sX st fin : State}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked sX)
    (mem : Mem.Store.MemPremises sX) (inv : ExecInvW W sX st)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    {acqrel : Bool} {datasize elsize n : Nat} {pair : Bool} {regsize : Nat}
    {rn_unknown rt_unknown : Bool} {rs rt rt2 : Nat} {tagchecked : Bool}
    (hd : datasize = 8 ∨ datasize = 16 ∨ datasize = 32 ∨ datasize = 64)
    (h : execute_aarch64_instrs_memory_exclusive_single acqrel datasize elsize .MemOp_STORE n pair
      regsize rn_unknown rt_unknown rs rt rt2 tagchecked st = .ok () fin) :
    ∃ (p : BitVec 64 × AccessDescriptor × BitVec datasize) (u : State) (b : Bool) (v : State),
      Leak.StxrFail.stxrPre acqrel datasize n pair rn_unknown rt_unknown rt rt2 tagchecked st =
        .ok p u ∧
      AArch64_ExclusiveMonitorsPass p.1 (Sail.Int.toNatChecked (Int.ediv datasize 8) : Int) u =
        .ok b v ∧
      Leak.StxrFail.stxrTail acqrel datasize rs p.1 p.2.1 p.2.2 b v = .ok () fin ∧
      (b = false → ∀ e ∈ eventDelta st fin, ¬ IsExplicitWrite e) := by
  obtain ⟨p, u, b, v, h1, hmon, h3, hu, htail⟩ := Leak.StxrFail.stxr_store_split h
  have hr : u.regs = st.regs := congrArg (fun x => x.1) hu
  have hm : u.mem = st.mem := congrArg (fun x => x.2.1) hu
  have ht : u.tags = st.tags := congrArg (fun x => x.2.2.1) hu
  have he : u.events = st.events := congrArg (fun x => x.2.2.2) hu
  have invu : ExecInvW W sX u := sI_same st u hr hm ht inv
  have width : SizeOK (Sail.Int.toNatChecked (Int.ediv datasize 8)) := by
    unfold SizeOK
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  refine ⟨p, u, b, v, h1, hmon, h3, fun hb => ?_⟩
  subst hb
  have hno := exclusivePass_noExplicitWrite hw ha ram mem invu host width hmon
  have hdelta : eventDelta st fin = eventDelta u v := by
    unfold eventDelta; rw [htail rfl, he]
  rw [hdelta]
  exact hno

open IsaWitness.ModelIface.Step.S3DcVa in
/-- **A logged explicit write means THIS run's store-exclusive succeeded (burn-5 r8 R8-1(b)).**
In the CT scope, if a successful STORE-form run logs any bridge explicit write, then its own
prelude result `p` and state `u` give a monitor check on `p.1` that returns `true`. This is the
form `runLxsxMT`'s soundness needs. -/
theorem stxr_explicitWrite_monitorPassed {W : Footprint} {sX st fin : State}
    (hw : WriteFpOK W) (ha : sX.regs.PSTATE.nRW = 0#1) (ram : DataMemoryBacked sX)
    (mem : Mem.Store.MemPremises sX) (inv : ExecInvW W sX st)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    {acqrel : Bool} {datasize elsize n : Nat} {pair : Bool} {regsize : Nat}
    {rn_unknown rt_unknown : Bool} {rs rt rt2 : Nat} {tagchecked : Bool}
    (hd : datasize = 8 ∨ datasize = 16 ∨ datasize = 32 ∨ datasize = 64)
    (h : execute_aarch64_instrs_memory_exclusive_single acqrel datasize elsize .MemOp_STORE n pair
      regsize rn_unknown rt_unknown rs rt rt2 tagchecked st = .ok () fin)
    (hx : ∃ e ∈ eventDelta st fin, IsExplicitWrite e) :
    ∃ (p : BitVec 64 × AccessDescriptor × BitVec datasize) (u v : State),
      Leak.StxrFail.stxrPre acqrel datasize n pair rn_unknown rt_unknown rt rt2 tagchecked st =
        .ok p u ∧
      AArch64_ExclusiveMonitorsPass p.1 (Sail.Int.toNatChecked (Int.ediv datasize 8) : Int) u =
        .ok true v ∧
      Leak.StxrFail.stxrTail acqrel datasize rs p.1 p.2.1 p.2.2 true v = .ok () fin := by
  obtain ⟨p, u, b, v, h1, h2, h3, hno⟩ :=
    stxr_fail_noExplicitWrite hw ha ram mem inv host hd h
  cases b with
  | false =>
    obtain ⟨e, he, hex⟩ := hx
    exact absurd hex (hno rfl e he)
  | true => exact ⟨p, u, v, h1, h2, h3⟩

end CTScope

end CertiFFI.Card.Rules.Release.Export.MemModelStxrFailScoped
