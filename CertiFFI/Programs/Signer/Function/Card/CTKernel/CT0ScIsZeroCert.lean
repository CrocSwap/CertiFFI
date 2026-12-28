/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCensus
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroDecode

/-! Eight user cycles, from an aligned scalar and public text and tables to the
caller’s return site. Each run has its own scalar words and register snapshot.
The cursor supplies the interrupt configuration, including absent BRBE. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (WalkBaseM)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtScIsZeroBlocks
set_option autoImplicit false
variable (hidden : Nat → Bool)

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Std.UserView
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

structure Setup (r0 : Regs) (u : State) : Prop where
  walk : WalkBaseM r0 u
  ic : featureAt u.regs .FEAT_PMUv3_ICNTR = false
  gcs : featureAt u.regs .FEAT_GCS = false
  enc : u.regs.«__ThisInstrEnc» ≠ .__T16
  zero : u.regs.PSTATE.BTYPE = 0#2

/-- An instruction that does not touch the branch type leaves it at zero. -/
theorem zeroStep {s t : State} {w : BitVec 32} {pc : BitVec 64}
    (r : IsaWitness.Release.Export.Walk.Ready s pc w) (hw : CertiFFI.Card.Walk.Continues w)
    (cyc : UserCycle Rat fullInventory s t) : t.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨_, _, _, B⟩ := r.start
  exact (IsaWitness.Release.Export.SvebM1b.next_btype_s3 B hw.av hw.ne cyc).trans r.next

theorem Setup.step {s t : State} {r0 : Regs} {w : BitVec 32} {pc : BitVec 64}
    (h : Setup r0 (seeReset s)) (r : IsaWitness.Release.Export.Walk.Ready s pc w)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w)
    (cyc : UserCycle Rat fullInventory s t) (wb : WalkBaseM r0 (seeReset t))
    (zero : t.regs.PSTATE.BTYPE = 0#2) :
    Setup r0 (seeReset t) := by
  obtain ⟨c, a, f, B⟩ := r.start
  have feat := IsaWitness.Release.Export.TwoRunCycleKeep.feat_keep B av cyc
  refine ⟨wb, (feat _).trans h.ic, (feat _).trans h.gcs, ?_, zero⟩
  change t.regs.«__ThisInstrEnc» ≠ .__T16
  rw [IsaWitness.Release.Export.TwoRunCycleKeep.enc_a64 B av cyc]
  intro he; cases he

theorem unsnoc {k : Nat} {a s : State}
    (run : RunG (UserCycle Rat fullInventory) (k+1) a s) :
    ∃ u, RunG (UserCycle Rat fullInventory) k a u ∧ UserCycle Rat fullInventory u s := by
  induction k generalizing a with
  | zero =>
    cases run with
    | succ e r => cases r; exact ⟨_, .zero _, e⟩
  | succ k ih =>
    cases run with
    | succ e r =>
      obtain ⟨u, front, last⟩ := ih r
      exact ⟨u, .succ e front, last⟩

/-- Every instruction before the return leaves the branch type alone. -/
theorem continuesAt (k : Nat) (hk : k < 7) : CertiFFI.Card.Walk.Continues (CtScIsZero.words k) :=
  CertiFFI.Card.Walk.OpStep.continues_of_ok (List.all_eq_true.mp
    (show (List.range 7).all (fun k => CertiFFI.Card.Walk.OpStep.wordContinuesOk (CtScIsZero.words k)) = true by decide +kernel)
    k (List.mem_range.mpr hk))

theorem prefixSetup {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base)
    {r0 : Regs} {k : Nat} (hk : k < 8) {a s : State}
    (start : scIsZeroStart E base retPC a) (init : Setup r0 (seeReset a))
    (al : a.regs.gpr[0].toNat % 8 = 0)
    (run : RunG (UserCycle Rat fullInventory) k a s) : Setup r0 (seeReset s) := by
  induction k generalizing s with
  | zero => cases run; exact init
  | succ k ih =>
    obtain ⟨u, front, last⟩ := unsnoc run
    have hu := ih (by omega) al front
    obtain ⟨_, cur, pairs⟩ := prefixFacts good det code (by omega) start al front
    by_cases hl : k < 2
    · obtain ⟨_, lo, hi, view⟩ := pairs hl
      have av := loadAvoid k hl
      have drop := IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av
      have cases01 : k = 0 ∨ k = 1 := by omega
      have ag : Agree g4Locs (seeReset u).regs s.regs := by
        apply pairAgree (x := pairFields k) (lo := lo) (hi := hi) cur.ready _ _ _ last
        all_goals rcases cases01 with rfl | rfl
        all_goals first | decide +kernel | exact ⟨by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, drop, cur.bt, fun h => by simp [pairFields] at h, view⟩
      exact hu.step cur.ready drop last (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
        (zeroStep cur.ready (continuesAt k (by omega)) last)
    · have av := regAvoid k (by omega) (by omega)
      exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
        (walkRegStep cur.ready av last hu.walk)
        (zeroStep cur.ready (continuesAt k (by omega)) last)

structure Entry (E : Env) (base retPC : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (a : State) : Prop where
  start : scIsZeroStart E base retPC a
  setup : Setup r0 (seeReset a)
  aligned : a.regs.gpr[0].toNat % 8 = 0
  image : PublicImage sec base (seeReset a)

def scIsZeroCert (E : Env) (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    (sec : Nat → Prop) (r0 : Regs) :
    CT0FnCert [CtScIsZero.listing]
      (kernelLLab (callerGpr hidden 0) sec (reached (Entry E base retPC sec r0) 0))
      (kernelLLab (callerGpr hidden 8) sec (reached (Entry E base retPC sec r0) 8)) := by
  apply certOfAuthority hidden E good det code back sec r0 _ (fun _ h => h.start)
  rintro k hk s ⟨a, h, run⟩
  obtain ⟨reg, cur, ld⟩ := prefixFacts good det code hk h.start h.aligned run
  have setup := prefixSetup good det code hk h.start h.setup h.aligned run
  have p := physicalOfImage (s := seeReset s) hk cur.ready.atPC (h.image.transport reg.walk)
    setup.walk setup.ic setup.gcs setup.enc setup.zero
  exact authority_of_cursor hidden (E := E) cur p (fun hl => (ld hl).1)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
end
