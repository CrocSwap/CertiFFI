/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Mapped
public import CertiFFI.Card.Execution.Release.Export.SveByteFrame
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open Exception.SvcDecode

def StoreEffectWith (failed : State → Prop) (s x : State) (w : BitVec 32) (p : BytePlan)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ Observed dataVATraceV3 x t p true p.lanes ∧
    (DescDisjoint s → El0PAInjOn s (fun a => a ∈ p.lanes.map p.va) →
      ∀ i ∈ p.lanes, ∀ pa, el0WritePA? s (p.va i) = some pa →
        t.mem.get? pa = some (sourceByte s w p i))) ∨
  ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
    failed t

def StoreEffect (s x : State) (w : BitVec 32) (p : BytePlan)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  StoreEffectWith (fun t => ∃ n ≤ p.lanes.length,
    Observed dataVATraceV3 x t p true (p.lanes.take n)) s x w p res

theorem storeEntryExact {s f x u : State} {c : Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (matched : MatchesChipFull gb10 x.regs) (ram : DataMemoryBacked x)
    (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (same : GateFrame {x with regs := Register.SEE.set see x.regs} u)
    (imm : Bool) (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (wb : WBMap s) (host : runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    let p := planOf s w true imm
    StoreEffectWith (fun t => TransferFault dataVATraceV3 x t p true) s x w p
      ((storeFinish w imm (SimdLength.lengthAt u.regs).toNat).run u) := by
  dsimp only
  have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready see inv.1.1.1
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1 seen
  obtain ⟨backed, memory, state⟩ := sveWalkFrame (see := see) ram mem inv same.1 same.2.1 live
  obtain ⟨ti, cfg, disj, map, regime⟩ := storeFetchTaken (see := see) H reach same.1 same.2.1
  obtain ⟨plan, src⟩ := storeFetchPlan (see := see) H reach same.1 imm
  obtain ⟨v, seed, fr, cut⟩ := storeFinishRun u w imm valid
  have regs : v.regs = u.regs := congrArg (·.regs) fr
  have iv : ExecInvW [] u v := readSame regs (congrArg (·.mem) fr) rfl state
  have events : v.events = x.events := (congrArg (·.events) fr).trans same.2.2.2
  rcases cut with walk | ⟨_, _, fault⟩
  · have desc (tag : Bool) : accSVEV2 .MemOp_STORE false true tag seed u.regs =
        accSVEV2 .MemOp_STORE false true tag seed v.regs := by rw [regs]
    rw [desc] at walk
    rw [← plan]
    rcases storeRunExit backed iv memory (map wb) (regime host) walk with
      ⟨t, ok, _⟩ | ⟨done, i, rest, y, t, split, err, _, _, _, ⟨δ, pre⟩, log, _⟩
    · rw [ok] at walk
      obtain ⟨_, ⟨δ, pre⟩, log, read⟩ :=
        storeReadback backed iv memory (map wb) (regime host) walk
      rw [eventDelta_of_append pre] at log
      rw [events] at pre
      refine .inl ⟨t, ok, ⟨δ, pre, log⟩, ?_⟩
      intro sep inj i hi pa addr
      obtain ⟨q, found, data⟩ := read (disj sep) (inj_of_taken inj ti cfg) i hi
      have eq := Option.some.inj (addr.symm.trans (el0WritePA_before ti (cfg _) found))
      rw [eq, data, src]
    · rw [eventDelta_of_append pre] at log
      rw [events] at pre
      exact .inr ⟨t, err, .inr ⟨done, i, rest, split, δ, pre, log⟩⟩
  · have chip : MatchesChipFull gb10 v.regs := by rw [regs, same.1]; exact matched
    obtain ⟨z, bad, kept⟩ := spFaultEvents v iv.1.1.1 chip
    exact .inr ⟨z, fault.trans bad, .inl ⟨[],
      by rw [kept, events, List.append_nil], rfl⟩⟩

theorem storeFaultTake {x t : State} {p : BytePlan} (h : TransferFault dataVATraceV3 x t p true) :
    ∃ n ≤ p.lanes.length, Observed dataVATraceV3 x t p true (p.lanes.take n) := by
  rcases h with quiet | ⟨done, i, rest, split, obs⟩
  · exact ⟨0, Nat.zero_le _, quiet⟩
  · exact ⟨done.length, by rw [split, List.length_append]; omega,
      by rw [split, List.take_left]; exact obs⟩

theorem storeEntry {s f x u : State} {c : Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (matched : MatchesChipFull gb10 x.regs) (ram : DataMemoryBacked x)
    (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (same : GateFrame {x with regs := Register.SEE.set see x.regs} u)
    (imm : Bool) (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (wb : WBMap s) (host : runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    StoreEffect s x w (planOf s w true imm)
      ((storeFinish w imm (SimdLength.lengthAt u.regs).toNat).run u) := by
  rcases storeEntryExact H reach matched ram mem inv same imm valid wb host with
    ok | ⟨t, err, fault⟩
  · exact .inl ok
  · exact .inr ⟨t, err, storeFaultTake fault⟩

end CertiFFI.Card.Rules.Std.SveV1
