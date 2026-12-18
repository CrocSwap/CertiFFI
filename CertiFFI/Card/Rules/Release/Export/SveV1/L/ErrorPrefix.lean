/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.ErrorPlan
public import CertiFFI.Card.Execution.Release.Export.SveCycleFacts
public import IsaWitness.Cycle.Export.SveV1.V
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
public import IsaWitness.Cycle.Export.UserFlatFrames
public import IsaWitness.ModelIface.Step.Export.UserResetFetch
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S3Fetch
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
open Exception.SvcDecode

open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength

theorem loadErrorPrefix {real : Type} [SailReal real] {s f x z : State}
    {c : Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    {w : BitVec 32} {ex : exception}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (matched : MatchesChipFull gb10 s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (err : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z)
    (a : Ld1bBi.Fields) (eq : Ld1bBi.encode a = w) :
    let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
    let mask := pValue (Ld1bBi.pg a) n s.regs
    let addr := Ld1bBi.address a.imm4.toInt n (base a.rn s.regs)
    EventsPrefix x z ∧ (dataVATraceV3 (eventDelta x z) = [] ∨
      ex = .Error_ExceptionTaken () ∧
      ∃ (done : List Nat) (i : Nat) (rest : List Nat) (cut : State) (d : AccessDescriptor),
        ((List.range' 0 n).filter fun j : Nat => Mask.active mask 8 j) = done ++ i :: rest ∧
        dataVATraceV3 (eventDelta x z) = done.map (fun j : Nat => (some (addr j).toNat, 1, false)) ∧
        Mem_read (addr i) 1 d cut = .error (.User ex) z) := by
  intro n mask addr
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  obtain ⟨ti, cfg, _⟩ := fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr H reach
  have hx : runVal (TranslationRegime EL0) x = some .Regime_EL20 := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (H.hdataBacked.cfg s.regs._PC)
    let tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts := inferInstance
    obtain ⟨_, a⟩ := tf.cfgAt_facts hk
    obtain ⟨_, b⟩ := tf.cfgAt_facts ((cfg _).trans hk)
    rw [b.regime, ← a.regime]
    exact host
  obtain ⟨pre, path⟩ := loadErrorPlan (reachedMatch H matched reach).1
    ((reachedReady H reach).1 _) hit ram mem inv (wbMap_of_takenInv wb ti cfg) hx err
  refine ⟨pre, ?_⟩
  obtain ⟨_, _, gpr, sp, _, pred, _, len, _⟩ := fetchView H reach
  have plan : planOf x w false true = planOf s w false true := by
    simp only [planOf, len, gpr, sp, pred]
  rw [plan] at path
  rcases path with empty | ⟨taken, done, i, rest, cut, d, split, rows, last⟩
  · exact .inl empty
  have lanes : ((List.range' 0 n).filter fun j : Nat => Mask.active mask 8 j) =
      (planOf s w false true).lanes := by
    have h := loadPlanLanes s w true
    rw [← eq, Ld1bBi.field_pg] at h
    rw [← eq]
    exact h
  have va (j : Nat) : addr j = (planOf s w false true).va j := by
    have h := loadPlanBi s w j
    rw [← eq, Ld1bBi.field_imm4, Ld1bBi.field_rn] at h
    have count : n = (lengthAt s.regs).toNat / 8 := storeCheckedDiv _ 8
    unfold addr
    rw [← eq, count]
    exact h
  refine .inr ⟨taken, done, i, rest, cut, d, lanes.trans split, ?_, ?_⟩
  · simp only [va, rows, BytePlan.rows]
  · rw [va]
    exact last

end CertiFFI.Card.Rules.Std.SveV1
