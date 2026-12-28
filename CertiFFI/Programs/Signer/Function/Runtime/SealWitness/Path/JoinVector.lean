/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.WriteVecSingle
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecLoad
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.JoinMem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.KitMem (TagEq)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open KitL1
variable {L : Layout} {o s t : State} {p q : Point} {m : Bytes}

open KitMem
theorem Visit.uniquePA (h : Visit L o p m s) {a : BitVec 64} {n : Nat}
    (low : a.toNat + n ≤ 2^55) :
    ∀ i < n, ∀ k < n, ∀ pa,
      el0ReadPA? (seeReset s) (a + BitVec.ofNat 64 i) = some pa →
      el0ReadPA? (seeReset s) (a + BitVec.ofNat 64 k) = some pa → i = k := by
  intro i hi k hk pa ei ek
  have bound (j : Nat) (hj : j < n) : (a + BitVec.ofNat 64 j).toNat < 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  obtain ⟨j,hj,eq⟩ := (h.track.pages.alias (a + BitVec.ofNat 64 i) 1).1 _
    (lowBit (bound k hk)) 0 (by decide) pa (by simpa using ei) ek
  have : j = 0 := by omega
  subst j
  unfold TagEq at eq
  simp only [BitVec.add_zero,tagLow (bound i hi),tagLow (bound k hk)] at eq
  have e := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at e
  omega

theorem Visit.vecWrite (h : Visit L o p m s) (e : Ordinary L p q)
    {rn : BitVec 5} {a va : BitVec 64} {n : Nat} (addr : va = a)
    (sp : rn.toNat = 31 → (p.sp != Align_bits p.sp 16) = false)
    (wr : Writable L a n)
    (mp : (List.range n).all (fun i => L.mapped (a + BitVec.ofNat 64 i)) = true)
    (sz : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (low : a.toNat + n ≤ 2 ^ 55) :
    VecWriteGuard s p.word rn va n := by
  rw [addr]
  exact ⟨e.nr,formAvoidsOkPL_append_left e.cont.av,h.bt e.clear,h.track.small,h.track.sep,
    h.track.pages.alias a n,by rw [h.sp]; exact sp,h.write wr,
    fun i hi => h.track.pages.normal _ (List.all_eq_true.mp mp i (List.mem_range.mpr hi)),
    h.uniquePA low,sz,low⟩

theorem Visit.vecResult (h : Visit L o p m s) (e : Ordinary L p q)
    {i j : Fin 32} {v u : BitVec 128} (r : VecPost s t i j v u)
    (pc : p.pc + 4#64 = q.pc) (g : p.gpr = q.gpr) (sp : p.sp = q.sp)
    (fl : q.flags = p.flags ∨ q.flags = none)
    (v0 : q.q0 = if 0 = j then some u else if 0 = i then some v else p.q0)
    (v1 : q.q1 = if 1 = j then some u else if 1 = i then some v else p.q1) :
    Visit L o q m t := by
  refine h.advance e r.cycle (by rw [r.pc,h.track.ready.atPC,pc])
    (r.gpr.trans (h.gpr.trans g)) (r.sp.trans (h.sp.trans sp)) ?_ ?_
    r.extra (.same (fun a _ => r.frame a)) (h.content.same (fun a _ => r.frame a))
  · rcases fl with fl | fl
    · exact h.preserveFlags fl r.flags
    · simp [fl]
  constructor
  · intro x hx
    refine (r.vec 0).trans ?_
    rw [v0] at hx
    split at hx <;> rename_i hj <;> simp only [hj,↓reduceIte]
    · exact Option.some.inj hx
    split at hx <;> rename_i hi <;> simp only [hi,↓reduceIte]
    · exact Option.some.inj hx
    · exact h.vec.1 x hx
  · intro x hx
    refine (r.vec 1).trans ?_
    rw [v1] at hx
    split at hx <;> rename_i hj <;> simp only [hj,↓reduceIte]
    · exact Option.some.inj hx
    split at hx <;> rename_i hi <;> simp only [hi,↓reduceIte]
    · exact Option.some.inj hx
    · exact h.vec.2 x hx
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
