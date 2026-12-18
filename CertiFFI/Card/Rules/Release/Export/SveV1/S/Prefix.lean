/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.FaultMemory
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Fields
import IsaWitness.ModelIface.Step.Export.S3WriteP
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Error
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Frames
public import IsaWitness.ModelIface.Arch.Export.SveV1.EntryBranch
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open CertiFFI.Card.Rules.Std.SveV1.St1bBi
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Bytes

open Leak.TypedMem IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Std.SimdLength

open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Cycle.Proof.User.Translation Exception.SvcDecode

theorem storeEntryMap {s y : State} {see : Int}
    (ram : DataMemoryBacked s) (inv : ExecInvW [] s s)
    (regs : y.regs = Register.SEE.set see s.regs) (mem : y.mem = s.mem)
    (wb : WBMap s) (host : runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    WBMap y ∧ runVal (TranslationRegime EL0) y = some .Regime_EL20 := by
  have taken : TakenInv s y := takenInv_congr' mem rfl inv.1.1.2.2.2.2.2
  have same (va : BitVec 64) : cfgAt y va = cfgAt s va := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ram.cfg va)
    have h := (SeeScope.cfgAt_See s see va).trans hk
    rw [hk]
    exact IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_some_of_regs
      (hMF := inferInstance) h regs
  refine ⟨wbMap_of_takenInv wb taken same, ?_⟩
  let tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts := inferInstance
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ram.cfg s.regs._PC)
  obtain ⟨_, a⟩ := tf.cfgAt_facts hk
  obtain ⟨_, b⟩ := tf.cfgAt_facts ((same _).trans hk)
  rw [b.regime, ← a.regime]
  exact host

namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

@[expose] def FailedRows (x : Fields) (s t : State) (ex : exception) : Prop :=
  let vl := (lengthAt s.regs).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
  ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State) (d : AccessDescriptor),
    ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) =
      done ++ i :: rest ∧
    dataVATraceV3 (eventDelta s t) = done.map (fun j : Nat => (some (addr j).toNat, 1, true)) ∧
    Mem_set (addr i) 1 d (lowByte (zValue (zt x) vl s.regs) (width x) i) u =
      .error (.User ex) t

theorem abortRows {s t : State} {x : Fields}
    (ram : DataMemoryBacked s) (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (wb : WBMap s) (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (abort : AbortMemory x s t) : FailedRows x s t (.Error_ExceptionTaken ()) := by
  obtain ⟨_, y, seed, yr, ym, ye, done, i, rest, u, cut, fold, _, iu, last, _⟩ := abort
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs yr
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready _ inv.1.1.1)
  obtain ⟨back, mem, state⟩ := sveWalkFrame ram memory inv yr ym live
  obtain ⟨map, regime⟩ := storeEntryMap ram inv yr ym wb host
  let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' state (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  let vl := (lengthAt s.regs).toNat
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
  let src := fun j : Nat => lowByte (zValue (zt x) vl s.regs) (width x) j
  let p := planOf s (encode x) true true
  obtain ⟨ids, va⟩ := fieldsAt s x
  have sub : done ⊆ p.lanes := by
    rw [show p.lanes = done ++ i :: rest from ids.trans cut]
    exact fun _ h => List.mem_append_left _ h
  obtain ⟨_, _, pre, log, _⟩ := storePass (src := src) (t := u) rfl rfl rfl el ns plain
    back state mem map regime sub (fold.mapCalls (by
      intro j _ a b h
      rw [va]
      exact h) (fun _ _ _ _ h => h))
  rcases storeByteOutcome (va := addr i) (src i) rfl rfl el ns plain back iu mem map regime with
    ⟨_, ok⟩ | ⟨_, bad, post, quiet, _⟩
  · cases last.symm.trans ok
  cases last.symm.trans bad
  refine ⟨done, i, rest, u, acc, cut, ?_, last⟩
  have eq : eventDelta s t = eventDelta y t := by simp only [eventDelta, ye]
  rw [eq, pre.eventDelta_append post, dataVATraceV3_append, log, quiet, List.append_nil]
  simp only [BytePlan.rows, p, va]

end St1bBi

theorem storeBiErrorPrefix {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (wb : WBMap s) (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    {ex : exception} (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User ex) t) :
    ∃ x, St1bBi.encode x = w ∧ EventsPrefix s t ∧
      (dataVATraceV3 (eventDelta s t) = [] ∨
        ex = .Error_ExceptionTaken () ∧ St1bBi.FailedRows x s t ex) := by
  have pre := (storeBiError chip ram memory inv ready hit err).1
  rcases storeBiAbortSplit chip ram memory inv ready hit err with
    ⟨_, quiet⟩ | ⟨rfl, x, word, fault⟩
  · obtain ⟨x, word⟩ := St1bBi.encode_onto w hit
    refine ⟨x, word, pre, .inl ?_⟩
    have same : t.events.toList = s.events.toList ++ [] := by rw [quiet, List.append_nil]
    rw [eventDelta_of_append same]
    rfl
  · exact ⟨x, word, pre, .inr ⟨rfl, St1bBi.abortRows ram memory inv wb host fault⟩⟩

theorem storeBiErrorEvents {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (wb : WBMap s) (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    {ex : exception} (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s =
      .error (.User ex) t) :
    let rows := dataVATraceV3 (eventDelta s t)
    EventsPrefix s t ∧ rows.length < 16 ∧ ∀ row ∈ rows, ∃ va, row = (some va, 1, true) := by
  obtain ⟨x, _, pre, quiet | ⟨_, done, i, rest, _, _, cut, log, _⟩⟩ :=
    storeBiErrorPrefix chip ram memory inv ready hit wb host err
  · simp only [quiet, pre, List.length_nil, List.not_mem_nil, false_implies, implies_true,
      and_true, true_and]
    decide
  let p := planOf s (St1bBi.encode x) true true
  have vl : p.vlBits = 128 := congrArg Int.toNat (matchedLength chip)
  have bound := (p.laneBound vl).1
  rw [show p.lanes = done ++ i :: rest from (St1bBi.fieldsAt s x).1.trans cut,
    List.length_append, List.length_cons] at bound
  dsimp only
  rw [log]
  refine ⟨pre, by rw [List.length_map]; omega, ?_⟩
  intro row member
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
  exact ⟨_, rfl⟩

end CertiFFI.Card.Rules.Std.SveV1
