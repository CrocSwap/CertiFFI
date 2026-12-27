/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Exit
public import IsaWitness.Release.Export.SveV1.S.Fetch
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import IsaWitness.Release.Export.SveV1.L.Dispatch
public import IsaWitness.Release.Export.SveBaseLog
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.UserView.Export.SveV1.V
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (loadByteError loadPass)
@[expose] public noncomputable section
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

theorem loadWalkConfig (ram : DataMemoryBacked x) (wb : WBMap x)
    (host : runVal (TranslationRegime EL0) x = some .Regime_EL20)
    (regs : v.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs)
    (mem : v.mem = x.mem) :
    WBMap v ∧ runVal (TranslationRegime EL0) v = some .Regime_EL20 := by
  have same (va : BitVec 64) : cfgAt v va = cfgAt x va := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (ram.cfg va)
    have h := (SeeScope.cfgAt_See x DeltaKey.ld1bBi.desc.see va).trans hk
    rw [hk]
    exact IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_some_of_regs
      (hMF := inferInstance) h regs
  constructor
  · intro va c hcfg ac hnf hrw alt halt pa a ng gp hok
    rw [same] at hcfg
    have hm : memOf v = memOf x := by unfold memOf; rw [mem]
    rw [hm] at halt
    exact wb va c hcfg ac hnf hrw alt halt pa a ng gp hok
  obtain ⟨c, cfg⟩ := Option.isSome_iff_exists.mp (ram.cfg x.regs._PC)
  let tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts := inferInstance
  obtain ⟨_, a⟩ := tf.cfgAt_facts cfg
  obtain ⟨_, b⟩ := tf.cfgAt_facts ((same _).trans cfg)
  rw [b.regime, ← a.regime]
  exact host

theorem loadErrorRead {p : BytePlan} {d : Fin 32} {tag : Bool} {seed : AccessDescriptor}
    (ram : DataMemoryBacked v) (mem : Mem.Store.MemPremises v) (inv : ExecInvW [] v v)
    (wb : WBMap v) (host : runVal (TranslationRegime EL0) v = some .Regime_EL20)
    (run : LoadRun p d (accSVEV2 .MemOp_LOAD false true tag seed v.regs) v
      (.error (.User ex) z)) :
    EventsPrefix v z ∧ ex = .Error_ExceptionTaken () ∧
    ∃ done i rest cut acc, p.lanes = done ++ i :: rest ∧
      dataVATraceV3 (eventDelta v z) = p.rows false done ∧
      Mem_read (p.va i) 1 acc cut = .error (.User ex) z := by
  let acc := accSVEV2 .MemOp_LOAD false true tag seed v.regs
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases run with ⟨u, value, _, _, ok⟩ | ⟨done, i, rest, u, e, t, cut, fold, last, bad⟩
  · obtain ⟨_, _, wr, _⟩ := loadWrite d value u
    cases ok.trans wr
  cases bad
  obtain ⟨iu, _, pre, rows⟩ := loadPass (p := p) rfl rfl el ns plain ram inv mem wb host fold
  change Mem_read (p.va i) 1 acc u = .error (.User ex) z at last
  obtain ⟨taken, _, _, post, empty⟩ := loadByteError rfl rfl el ns plain ram iu mem wb host last
  refine ⟨pre.trans post, taken, done, i, rest, u, acc, cut, ?_, last⟩
  rw [pre.eventDelta_append post, dataVATraceV3_append, rows, empty, List.append_nil]

end CertiFFI.Card.Rules.Std.SveV1
