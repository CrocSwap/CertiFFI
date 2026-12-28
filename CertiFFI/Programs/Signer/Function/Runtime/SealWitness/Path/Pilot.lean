/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Readback
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.StpPre
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.LdpPost
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Bl
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import CertiFFI.Card.Rules.Release.Export.LineCert.Progress
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
public import CertiFFI.Card.Rules.Release.Export.LineCert.NextAt
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CloneNext

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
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
open Forms.LoadStore Forms.Branch
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)

/-- Three instructions in a synthetic code image. Every premise refers to
the initial state or static instruction data. -/
structure Pilot (s : State) (p : BitVec 64) (a b c : BitVec 32) (x : StpPre.Fields)
    (y : LdpPost.Fields) (z : BitVec 26) : Prop where
  first : Ready s p a
  store : StpPreGuard s a x
  more : Continues a
  leaf : ∀ i < 16, NormalLeaf (seeReset s) (pairAddr s x + BitVec.ofNat 64 i)
  align : (pairAddr s x != Align_bits (pairAddr s x) 16) = false
  next : FetchAt s (p + 4#64) b
  last : FetchAt s (p + 8#64) c
  low : p.toNat + 12 ≤ 2 ^ 55
  disjoint : ∀ i, 4 ≤ i → i < 12 →
    ¬ IsaWitness.Release.Export.KitMem.InFoot (pairAddr s x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
      (p + BitVec.ofNat 64 i)
  cf : classifyForm b = some LdpPost.form
  enc : LdpPost.encode y = b
  sf : y.sf = 1#1
  wb : LdpPost.ovWB y = false
  ov : LdpPost.ovLDP y = false
  stack : y.Rn = 31#5
  rt : y.Rt.toNat ≠ 31
  rt2 : y.Rt2.toNat ≠ 31
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord b = true
  cont : Continues b
  blcf : classifyForm c = some BL.form
  blenc : BL.encode z = c
  blnr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord c = true
  blav : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid c
  target : ∀ r : Regs, r._PC = p + 8#64 → (BL.target z r).toNat < 2 ^ 55

private theorem lowBit {p : BitVec 64} (low : p.toNat + 12 ≤ 2 ^ 55)
    (i : Nat) (hi : i < 12) : (p + BitVec.ofNat 64 i).getLsbD 55 = false := by
  rw [BitVec.getLsbD, Nat.testBit]
  have hl : (p + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hl]
  rfl

private theorem assocPC (p : BitVec 64) (i j : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i+j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem Pilot.run {s : State} {p : BitVec 64} {a b c : BitVec 32} {x : StpPre.Fields}
    {y : LdpPost.Fields} {z : BitVec 26} (h : Pilot s p a b c x y z) :
    ∃ t u v, Steps s [s, t, u] v ∧ StpPrePost s t x ∧ Ready t (p + 4#64) b ∧
      LdpPostResult t u y (source s x.Rt) (source s x.Rt2) ∧ Ready u (p + 8#64) c ∧
      BlPost u v z := by
  obtain ⟨t, _, _, st⟩ := stpPre h.first h.store
  have preserve (j : Nat) (hj : 4 ≤ j) (hk : j ≤ 8) (w : BitVec 32)
      (ft : FetchAt s (p + BitVec.ofNat 64 j) w) :
      FetchAt t (p + BitVec.ofNat 64 j) w := by
    apply ft.keep h.first st.cycle h.store.av
    intro i hi
    rw [el0ReadByte_seeReset, assocPC]
    exact st.frame _ (lowBit h.low _ (by omega)) (h.disjoint _ (by omega) (by omega))
  have lt4 := lowBit h.low 4 (by decide)
  have lt8 := lowBit h.low 8 (by decide)
  have lt0 : p.getLsbD 55 = false := by simpa using lowBit h.low 0 (by decide)
  have tp : t.regs._PC = p + 4#64 := by rw [st.pc, h.first.atPC]
  obtain ⟨r, sm, bt⟩ := CertiFFI.Card.Walk.Ready.advance h.first h.store.oa h.more st.cycle tp
    (lt4.trans lt0.symm) (preserve 4 (by decide) (by decide) b h.next)
  have g : LdpPostGuard t b y (source s x.Rt) (source s x.Rt2) :=
    ⟨h.cf, h.enc, h.sf, h.wb, h.ov, h.stack, h.rt, h.rt2, h.nr,
      formAvoidsOkPL_append_left h.cont.av, bt, sm, by rw [st.sp]; exact h.align,
      st.loadView h.first h.store h.leaf⟩
  obtain ⟨u, _, _, ld⟩ := ldpPost r g
  have last : FetchAt u (p + 8#64) c := by
    apply (preserve 8 (by decide) (by decide) c h.last).keep r ld.cycle g.av
    intro i hi
    rw [el0ReadByte_seeReset]
    exact ld.frame _ (by rw [show p + 8#64 + BitVec.ofNat 64 i =
      p + BitVec.ofNat 64 (8 + i) from assocPC p 8 i]; exact lowBit h.low _ (by omega))
  have up : u.regs._PC = p + 8#64 := by rw [ld.pc, tp, BitVec.add_assoc]; rfl
  obtain ⟨r', _, bt'⟩ := CertiFFI.Card.Walk.Ready.advance r sm h.cont ld.cycle up (lt8.trans lt4.symm) last
  have gb : BlGuard u c z := ⟨h.blcf, h.blenc, h.blnr, h.blav, bt',
    CertiFFI.Card.Walk.Ready.keepSep r g.av ld.cycle g.view.1, h.target _ up⟩
  obtain ⟨v, _, _, branch⟩ := bl r' gb
  exact ⟨t, u, v, Steps.prepend st.cycle (.prepend ld.cycle (.prepend branch.cycle (.nil v))),
    st, r, ld, r', branch⟩
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
