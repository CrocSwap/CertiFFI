/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import CertiFFI.Card.Walk.RegionSteps
import IsaWitness.Release.Export.UserSveReached

/-! One cycle of a floating-point instruction that uses registers only. It may read the flags and FPCR, write new flags, and set bits in FPSR;
FPCR stays. SimdCompare.lean uses it. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Simd CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
open IsaWitness.Std.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export.Walk (Ready)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Cycle.Proof.User IsaWitness.Std.BtiStep
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardCore

/-- What an instruction has done before the end of its cycle. `out = none`: the flags are as before. -/
structure EffectF (s t : State) (out : Option (BitVec 4)) (g : Vector (BitVec 64) 31) (v : Bank) : Prop where
  pc : t.regs._PC = s.regs._PC
  bt : Register.__BranchTaken.get t.regs = Register.__BranchTaken.get s.regs
  el : t.regs.PSTATE.EL = s.regs.PSTATE.EL
  flags : match out with
    | none => t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧ t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V
    | some f => OpStep.flagsMatch (some f) t
  mem : t.mem = s.mem
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  extra : ExtraKept s.regs t.regs
  gpr : t.regs.gpr = g
  vec : bank t = v

/-- The program of one case, from a state that shows the registers, flags and FPCR of the snapshot, ends normally with this effect. -/
def CaseFp (a : Snap) (c : BitVec 64) (out : Option (BitVec 4)) (g : Vector (BitVec 64) 31) (v : Bank)
    (p : Prog) (gate : State → Prop := fun _ => True) : Prop :=
  ∀ u : State, Enabled u → u.regs.gpr = a.core.g → bank u = a.v → OpStep.flagsMatch a.core.fl u → u.regs.FPCR = c →
    (∀ see : Int, ∀ m : State, m.regs = Register.SEE.set see u.regs → btiFault m = false) →
    gate u → ∃ t, p.run u = .ok () t ∧ EffectF u t out g v

/-- The flags of the next snapshot. -/
def nextFlags (a : Snap) (out : Option (BitVec 4)) : Option (BitVec 4) := match out with | none => a.core.fl | some f => some f

private theorem decodedEffect {w : BitVec 32} {a : Snap} {g : Vector (BitVec 64) 31}
    {v : Bank} {c0 : BitVec 64} {out : Option (BitVec 4)} {gate : State → Prop}
    (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (prog : ∀ c ∈ D.cases, CaseFp a c0 out g v (c.prog Rat x) gate)
    (d : DecodedForm fullInventory) (hd : classify fullInventory w = some d)
    (cs : Case d.witness.spec.Fields) (hc : cs ∈ d.witness.spec.cases) :
    CaseFp a c0 out g v (cs.prog Rat d.fields) gate := by
  unfold classify at hd
  rw [hcf] at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rename_i W hinv
    split at hd
    · rename_i hm
      cases hd
      have can : IsaWitness.Forms.Export.Inventory.canon (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl f = some W := by
        rw [canon_eq_full (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl]
        exact hinv
      refine canon_transfer (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := IsaWitness.Release.Export.FormInventory.quiet)) rfl f D hdata W can
        (fun F cases enc => Function.Injective enc →
          ∀ c ∈ cases, ∀ y : F, enc y = w → CaseFp a c0 out g v (Case.prog c Rat y) gate) ?_
        W.spec.encode_inj cs hc _ (Classical.choose_spec (W.spec.encode_onto _ hm.1 hm.2))
      intro inj c mem y he
      rw [show y = x from inj (he.trans hx.symm)]
      exact prog c mem
    · cases hd

/-- The state after the whole cycle of the instruction. -/
theorem fpPost {s₀ s : State} {a : Snap} {pc : BitVec 64} {w : BitVec 32}
    {E : Region.Env} {g : Vector (BitVec 64) 31} {v : Bank} {c0 : BitVec 64} {out : Option (BitVec 4)} {gate : State → Prop}
    (r : Ready s pc w) (guard : RegGuard s w) (snap : atSnap s₀ a s) (ctl : s.regs.FPCR = c0)
    (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (prog : ∀ c ∈ D.cases, CaseFp a c0 out g v (c.prog Rat x) gate)
    (enable : ∀ u, (∃ sF drawn, ReachExec (seeReset s) sF u drawn w) → Enabled u ∧ gate u) :
    ∃ t, Post E s t ⟨{ a.core with g := g, fl := nextFlags a out }, v⟩ := by
  obtain ⟨c, acc, q, B⟩ := r.start
  have site : LineCert.siteReg w (seeReset s) := by
    rintro idx m ⟨sF, draw, hr⟩ y hy
    have h := site_bti IsaWitness.Export.S4.s4_fetchInstr idx B.H hr guard.bt
    unfold btiFault at h ⊢
    rw [hy]; exact h
  have run : ∀ (d : DecodedForm fullInventory) (_ : classify fullInventory w = some d)
      (cs : Case d.witness.spec.Fields) (_ : cs ∈ d.witness.spec.cases)
      (u : State), (∃ sF drawn, ReachExec (seeReset s) sF u drawn w) →
      ∃ t, (cs.prog Rat d.fields).run u = .ok () t ∧ EffectF u t out g v := by
    intro d hd cs hc u reach
    obtain ⟨en, hg⟩ := enable u reach
    obtain ⟨sF, drawn, hr⟩ := reach
    have hp := projRegs_of_reachExec IsaWitness.Export.C2.cfgAtControlLocal
      IsaWitness.Export.S4.s4_fetchInstr B.H hr
    exact decodedEffect f D hdata hcf x hx prog d hd cs hc u en
      ((reach_regs IsaWitness.Export.S4.s4_fetchInstr B.H hr).1.trans snap.1.2.1)
      ((congrArg UserRegs.vlow hp).trans snap.2.1)
      (by
        have pst := (reach_regs IsaWitness.Export.S4.s4_fetchInstr B.H hr).2.2
        exact OpStep.flagsMatch_of_eq snap.1.2.2.2.1 (congrArg (·.N) pst) (congrArg (·.Z) pst) (congrArg (·.C) pst) (congrArg (·.V) pst))
      ((congrArg UserRegs.fpControl hp).trans ctl)
      (fun k => site k u ⟨sF, drawn, hr⟩) hg
  have arm : FormRunOkAt Rat fullInventory (seeReset s) w := by
    intro sF sX sExec drawn d cs reach hform
    obtain ⟨hc, _, hr⟩ := hform
    rcases hr with ⟨hd, rfl⟩ | ⟨d0, c0, _, hd, hc0, _, herr, _⟩
    · obtain ⟨t, ok, eff⟩ := run d hd cs hc _ ⟨sF, drawn, reach⟩
      refine ⟨t, ok, ?_⟩
      rw [eff.el, (reach_regs IsaWitness.Export.S4.s4_fetchInstr B.H reach).2.2]
      exact r.el
    · obtain ⟨_, ok, _⟩ := run d0 hd c0 hc0 sX ⟨sF, drawn, reach⟩
      rw [ok] at herr
      cases herr
  obtain ⟨t, cyc⟩ := r.progress guard.nr arm
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B guard.av cyc
  have cfg : ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
    intro q
    rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
    exact (h2.2 q).trans (h1.2 q)
  obtain ⟨_, _, H, hcs, hWR, hRS, hf, _⟩ :=
    CertiFFI.Card.Walk.Ready.line r (site := LineCert.siteReg w) site
  have hend := kit_hend_of (w := w) H hcs hWR hRS cyc.1
  obtain ⟨_, hout, hnexc, _⟩ := (show InstrCycle Rat fullInventory (seeReset s) t from cyc)
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hf w' sFetch hfetch
    subst w'
    obtain ⟨sF, drawn, hr⟩ := hexec
    have endAgree := hend sX sExec sMid d cs hform ⟨sF, drawn, hr⟩
    obtain ⟨hc, _, route⟩ := hform
    rcases route with ⟨hd, rfl⟩ | ⟨d0, c0, _, hd0, hc0, _, herr, _⟩
    · obtain ⟨u, ok, eff⟩ := run d hd cs hc _ ⟨sF, drawn, hr⟩
      have same : u = sMid := by
        rcases hmid with h | ⟨h, _⟩ <;> rw [ok] at h <;> cases h
        rfl
      subst u
      have ha := endAgree ok
      have hp := projRegs_of_reachExec IsaWitness.Export.C2.cfgAtControlLocal
        IsaWitness.Export.S4.s4_fetchInstr B.H hr
      obtain ⟨_, p, pst⟩ := reach_regs IsaWitness.Export.S4.s4_fetchInstr B.H hr
      have bt : Register.__BranchTaken.get sExec.regs = false := (IsaWitness.Std.SveV1.reachedPc (reachFetchHyp B.H) hr).2
      have pc' := hendp.pcAdvance
      rw [eff.bt, bt, eff.pc, p] at pc'
      have mem := Step.bytes_of_reach IsaWitness.Export.C2.cfgAtControlLocal
        IsaWitness.Export.S4.s4_fetchInstr B.H hr guard.sep (hendp.memPreserved.trans eff.mem) cfg
      obtain ⟨sp, z, _⟩ := KitL1.kept_of_endAgree ha
      obtain ⟨n, zero, carry, overflow⟩ := KitL1.nzcv_of_endAgree ha
      refine ⟨t, cyc, pc', ?_, (fun j _ _ => (mem j).trans (IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset s j)),
        (gpr_of_endAgree ha).trans eff.gpr, ?_, ?_, ?_, ?_⟩
      · exact extraKept_trans (extraKept_of_prefix hp pst)
          (extraKept_trans eff.extra (extraKept_of_endAgree ha))
      · have us := congrArg UserRegs.sp hp
        simp only [projRegs] at us
        exact sp.trans (eff.sp.trans (us.trans snap.1.2.2.1))
      · have fl := eff.flags
        cases out with
        | none =>
          obtain ⟨fn, fz, fc, fv⟩ := fl
          rw [pst] at fn fz fc fv
          exact OpStep.flagsMatch_of_eq snap.1.2.2.2.1 (n.trans fn) (zero.trans fz) (carry.trans fc) (overflow.trans fv)
        | some f => exact OpStep.flagsMatch_of_eq fl n zero carry overflow
      · intro j hj
        rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, mem]
        exact snap.1.2.2.2.2 j hj
      · change bank t = v
        rw [← eff.vec]
        unfold bank
        rw [z]
    · obtain ⟨_, ok, _⟩ := run d0 hd0 c0 hc0 sX ⟨sF, drawn, hr⟩
      rw [ok] at herr
      cases herr

/-- One instruction with the timing record: from a snapshot with this FPCR to the next one with the same FPCR. -/
theorem fpTimed {E : Env} (good : E.Safe) (det : OpStep.CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {s₀ : State} {a : Snap} {c0 : BitVec 64} {out : Option (BitVec 4)}
    {g : Vector (BitVec 64) 31} {v : Bank}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (nr : CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (hc : KeepsControls w) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (prog : ∀ c ∈ D.cases, CaseFp a c0 out g v (c.prog Rat x)) :
    Simd.Timed 1 E pc nextPC (fun s => atSnap s₀ a s ∧ s.regs.FPCR = c0)
      (fun t => atSnap s₀ ⟨{ a.core with g := g, fl := nextFlags a out }, v⟩ t ∧ t.regs.FPCR = c0) := by
  intro s start pre
  obtain ⟨t, r, run, stop, post⟩ := contractTimedWith (P := fun s => s.regs.FPCR = c0) (s₀ := s₀) (a := a)
    (z := ⟨{ a.core with g := g, fl := nextFlags a out }, v⟩) good det mem nextMem hw hnext hc
    (by
      intro s _ cur pre ctl
      refine fpPost cur.ready (OpStep.regGuardOf cur hw nr) pre ctl f D hdata hcf x hx prog ?_
      rintro u ⟨sF, drawn, hr⟩
      obtain ⟨_, _, _, B⟩ := cur.ready.start
      exact ⟨pre.2.2.reach B.H hr, trivial⟩) s start pre
  exact ⟨t, r, run, stop, post, run.extra.1.trans pre.2⟩

end CertiFFI.Card.Walk.Simd
end
