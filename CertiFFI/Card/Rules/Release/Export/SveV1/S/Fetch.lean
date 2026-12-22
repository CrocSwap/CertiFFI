/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope
public import IsaWitness.Cycle.Export.SveV1.V
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Closed
public import IsaWitness.Release.Export.SveV1.V.Controls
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
open Exception.SvcDecode

theorem storeFetchTaken {s f x u : State} {c : Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (regs : u.regs = Register.SEE.set see x.regs) (mem : u.mem = x.mem) :
    TakenInv s u ∧ (∀ va, cfgAt u va = cfgAt s va) ∧
    (DescDisjoint s → DescDisjoint u) ∧ (WBMap s → WBMap u) ∧
    (runVal (TranslationRegime EL0) s = some .Regime_EL20 →
      runVal (TranslationRegime EL0) u = some .Regime_EL20) := by
  obtain ⟨ti, cfg, alt, ha, hm⟩ := fetchTaken IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr H reach
  have taken : TakenInv s u := takenInv_congr' mem rfl ti
  have same (va : BitVec 64) : cfgAt u va = cfgAt s va := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (H.hdataBacked.cfg va)
    have h := (SeeScope.cfgAt_See x see va).trans ((cfg va).trans hk)
    rw [hk]
    exact IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_some_of_regs
      (hMF := inferInstance) h regs
  have scope : InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  refine ⟨taken, same, desc_of_update scope.cfg ha (mem.trans hm) taken same,
    fun wb => wbMap_of_takenInv wb taken same, ?_⟩
  intro host
  let tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts := inferInstance
  obtain ⟨_, a⟩ := tf.cfgAt_facts scope.cfg
  obtain ⟨_, b⟩ := tf.cfgAt_facts ((same _).trans scope.cfg)
  rw [b.regime, ← a.regime]
  exact host

theorem storeFetchPlan {s f x u : State} {c : Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (regs : u.regs = Register.SEE.set see x.regs) (imm : Bool) :
    planOf u w true imm = planOf s w true imm ∧
    ∀ p i, sourceByte u w p i = sourceByte s w p i := by
  obtain ⟨_, _, gpr, sp, z, pred, _, len, _⟩ := fetchView H reach
  constructor
  · have vl : SimdLength.lengthAt u.regs = SimdLength.lengthAt s.regs := by
      rw [regs]
      exact len
    simp only [planOf, vl, show u.regs.gpr = s.regs.gpr by rw [regs]; exact gpr,
      show u.regs.SP_EL0 = s.regs.SP_EL0 by rw [regs]; exact sp,
      show u.regs._P = s.regs._P by rw [regs]; exact pred]
  · intro p i
    have vz : u.regs._Z = s.regs._Z := by rw [regs]; exact z
    rw [sourceByte, sourceByte, sveViewFacts.vector, sveViewFacts.vector, vz]

end CertiFFI.Card.Rules.Std.SveV1
