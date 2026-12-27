/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.ErrorRead
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Rows
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.UserView.Export.SveV1.V
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (loadDispatchBI spFaultEvents)
@[expose] public noncomputable section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.ByteStopL
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem Bytes
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength
variable {x v z : State} {ex : exception} {w : BitVec 32}

theorem loadErrorPlan {real : Type} [SailReal real]
    (matched : MatchesChipFull gb10 x.regs) (ready : Ready .ld1bBi x)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (wb : WBMap x) (host : runVal (TranslationRegime EL0) x = some .Regime_EL20)
    (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z) :
    let p := planOf x w false true
    EventsPrefix x z ∧ (dataVATraceV3 (eventDelta x z) = [] ∨
      ex = .Error_ExceptionTaken () ∧
      ∃ done i rest cut acc, p.lanes = done ++ i :: rest ∧
        dataVATraceV3 (eventDelta x z) = p.rows false done ∧
        Mem_read (p.va i) 1 acc cut = .error (.User ex) z) := by
  intro p
  have path := loadDispatchBI (real := real) matched ram mem inv ready hit
  dsimp only at path
  rw [err] at path
  rcases path with stop | ⟨_, u, gate, run⟩
  · have log : z.events = x.events := (CertiFFI.Card.Rules.Std.SveV1.ByteStopL.errorFrame stop).2.1
    exact ⟨.of_eq log, .inl (by simp [eventDelta, log, dataVATraceV3])⟩
  obtain ⟨v, seed, same, paths⟩ := loadFinishRun u w true (by simp)
  have fr : GateFrame u v := by rw [same]; exact ⟨rfl, rfl, rfl, rfl⟩
  have full := gate.trans fr
  have regs : v.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs := full.1
  have log : v.events = x.events := full.2.2.2
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready
    DeltaKey.ld1bBi.desc.see inv.1.1.1
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs seen
  have plan : planOf u w false true = p := by
    unfold p planOf
    rw [gate.1]
    rfl
  rcases paths with walk | ⟨_, _, sp⟩
  · obtain ⟨rv, mv, iv⟩ := sveWalkFrame ram mem inv regs full.2.1 live
    obtain ⟨wv, hv⟩ := loadWalkConfig ram wb host regs full.2.1
    have body : LoadRun p (w.extractLsb' 0 5).toFin
        (accSVEV2 .MemOp_LOAD false true ((w.extractLsb' 5 5).toNat != 31) seed v.regs)
        v (.error (.User ex) z) := by
      rw [run, ← plan, fr.1]
      exact walk
    obtain ⟨pre, taken, done, i, rest, cut, acc, split, rows, last⟩ :=
      loadErrorRead rv mv iv wv hv body
    refine ⟨(EventsPrefix.of_eq log).trans pre,
      .inr ⟨taken, done, i, rest, cut, acc, split, ?_, last⟩⟩
    simpa only [eventDelta, log] using rows
  · have mt : MatchesChipFull gb10 v.regs := by rw [regs]; exact matched
    obtain ⟨a, fault, events⟩ := spFaultEvents v live mt
    have eq := (run.trans sp).trans fault
    cases eq
    have sameLog := events.trans log
    exact ⟨.of_eq sameLog, .inl (by simp [eventDelta, sameLog, dataVATraceV3])⟩

theorem loadErrorEvents {real : Type} [SailReal real] {floor : Option Int}
    (sel : select w floor = some (.extra .ld1bBi))
    (matched : MatchesChipFull gb10 x.regs) (ready : Ready .ld1bBi x)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (wb : WBMap x) (host : runVal (TranslationRegime EL0) x = some .Regime_EL20)
    (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z) :
    EventsPrefix x z ∧ (dataVATraceV3 (eventDelta x z)).length ≤ 16 ∧
      ∀ row ∈ dataVATraceV3 (eventDelta x z), ∃ va, row = (some va, 1, false) := by
  obtain ⟨pre, path⟩ :=
    loadErrorPlan matched ready (selectIff.mp sel).1 ram mem inv wb host err
  refine ⟨pre, ?_⟩
  rcases path with empty | ⟨_, done, i, rest, _, _, split, rows, _⟩
  · simp [empty]
  rw [rows, BytePlan.rows, List.length_map]
  constructor
  · have bound := ((planOf x w false true).laneBound
      (congrArg Int.toNat (matchedLength matched))).1
    rw [split, List.length_append, List.length_cons] at bound
    omega
  intro row h
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  exact ⟨_, rfl⟩

end CertiFFI.Card.Rules.Std.SveV1
