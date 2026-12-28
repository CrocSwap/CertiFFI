/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Frames
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonicalDecode
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonicalCensus

/-! Twenty-nine user cycles, from an aligned scalar and public text and tables to the
caller’s return site. Each run has its own scalar words and register snapshot.
The cursor supplies the interrupt configuration, including absent BRBE. -/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonical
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
open CtScIsCanonicalBlocks
open CT0ScIsZero (Setup zeroStep extraFor AuthorityFor PairSource ImageAt physicalOfImageAt authorityFor_cursor same_run sourceOfRead unsnoc)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
set_option autoImplicit false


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

theorem prefixFacts {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base)
    {k : Nat} (hk : k < CtScIsCanonical.count) {a s : State}
    (start : Start E base retPC a)
    (al : a.regs.gpr[0].toNat % 8 = 0)
    (run : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScIsCanonical.words k) ∧
    (load k → PairSource (seeReset s) (ldpVA (fields k) (seeReset s).regs) ∧
      ∃ lo hi, LineCert.LdpView (ldpVA (fields k) (seeReset s).regs) lo hi (seeReset s)) := by
  change k < 29 at hk
  obtain ⟨ha, g, sp, fl, V, lo, hi, lo', hi', st, ok, _⟩ := start
  rw [st.2.1] at al
  have facts : Region.Run E k a s ∧ At E (pcAt base k) s ∧
      block0State a base g sp fl V lo hi lo' hi' k s := by
    by_cases z : k = 0
    · subst k
      cases run
      exact ⟨Region.Run.refl _ _, ha, st⟩
    obtain ⟨u, r, reg, hat, hst⟩ := block0Prefix E good det a base g sp fl V lo hi lo' hi'
      code ok k (by omega) (by omega) a ha st
    cases same_run run r
    rw [Nat.zero_add] at hat
    exact ⟨reg, hat, hst⟩
  obtain ⟨reg, ⟨_, w, hw, cur⟩, ss⟩ := facts
  rw [det _ _ _ hw (code k hk)] at cur
  refine ⟨reg, cur, ?_⟩
  intro h

  rcases h with rfl | rfl
  · change atState a (b0_g_1 base g sp fl V lo hi lo' hi') sp fl V s at ss
    change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
    rw [ss.2.1]
    refine ⟨?_, lo, hi, ldpView_of_atState cur ss ok.hRead_1⟩
    apply sourceOfRead ss ok.hRead_1
    change ((b0_g_1 base g sp fl V lo hi lo' hi')[0] + 0#64).toNat % 8 = 0
    simpa [b0_g_1, Vector.setIfInBounds] using al
  · change atState a (b0_g_15 base g sp fl V lo hi lo' hi') sp
      (some (b0_fl_15 base g sp fl V lo hi lo' hi')) V s at ss
    change PairSource _ (s.regs.gpr[0] + _) ∧ ∃ x y, LineCert.LdpView (s.regs.gpr[0] + _) x y _
    rw [ss.2.1]
    refine ⟨?_, lo', hi', ldpView_of_atState cur ss ok.hRead_15⟩
    apply sourceOfRead ss ok.hRead_15
    have x : (b0_g_15 base g sp fl V lo hi lo' hi')[0] = g[0] := by
      simp only [b0_g_1, b0_g_2, b0_g_3, b0_g_4, b0_g_5, b0_g_6, b0_g_7, b0_g_8, b0_g_9, b0_g_10, b0_g_11, b0_g_12, b0_g_13, b0_g_14, b0_g_15,
        Vector.getElem_setIfInBounds, IsaWitness.Forms.Impl.Forms.Conditional.Csinc.operands, BitVec.reduceToNat, Nat.reduceEqDiff, ↓reduceIte]
    change ((b0_g_15 base g sp fl V lo hi lo' hi')[0] + 16#64).toNat % 8 = 0
    rw [x, BitVec.toNat_add, show (16#64).toNat = 16 from rfl]
    omega


/-- Every instruction before the return leaves the branch type alone. -/
theorem continuesAt (k : Nat) (hk : k < 28) : CertiFFI.Card.Walk.Continues (CtScIsCanonical.words k) :=
  CertiFFI.Card.Walk.OpStep.continues_of_ok (List.all_eq_true.mp
    (show (List.range 28).all (fun k => CertiFFI.Card.Walk.OpStep.wordContinuesOk (CtScIsCanonical.words k)) = true by decide +kernel)
    k (List.mem_range.mpr hk))

theorem prefixSetup {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base)
    {r0 : Regs} {k : Nat} (hk : k < CtScIsCanonical.count) {a s : State}
    (start : Start E base retPC a) (init : Setup r0 (seeReset a))
    (al : a.regs.gpr[0].toNat % 8 = 0)
    (run : RunG (UserCycle Rat fullInventory) k a s) : Setup r0 (seeReset s) := by
  change k < 29 at hk
  induction k generalizing s with
  | zero => cases run; exact init
  | succ k ih =>
    obtain ⟨u, front, last⟩ := unsnoc run
    have hu := ih al front (by omega)
    obtain ⟨_, cur, pairs⟩ := prefixFacts good det code (show k < 29 by omega) start al front
    by_cases hl : load k
    · obtain ⟨_, lo, hi, view⟩ := pairs hl
      have av := loadAvoid k hl
      have drop := IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av
      have cases01 : k = 1 ∨ k = 15 := hl
      have ag : Agree g4Locs (seeReset u).regs s.regs := by
        apply pairAgree (x := fields k) (lo := lo) (hi := hi) cur.ready _ _ _ last
        all_goals rcases cases01 with rfl | rfl
        all_goals first | decide +kernel | exact ⟨by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
          by decide +kernel, drop, cur.bt, fun h => by change (0 : Nat) = 31 at h; contradiction, view⟩
      exact hu.step cur.ready drop last (walkStep cur.ready av (fun _ h => h) ag last hu.walk)
        (zeroStep cur.ready (continuesAt k (by omega)) last)
    · have av := regAvoid k (by omega) (fun e => hl (.inl e)) (fun e => hl (.inr e))
      exact hu.step cur.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) last
        (walkRegStep cur.ready av last hu.walk)
        (zeroStep cur.ready (continuesAt k (by omega)) last)

structure Entry (E : Env) (base retPC : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (a : State) : Prop where
  start : Start E base retPC a
  setup : Setup r0 (seeReset a)
  aligned : a.regs.gpr[0].toNat % 8 = 0
  image : ImageAt sec (pcAt base) CtScIsCanonical.count (seeReset a)

def canonicalCert (E : Env) (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    (sec : Nat → Prop) (r0 : Regs) :
    CT0FnCert [CtScIsCanonical.listing]
      (kernelLLab (mask 0) sec (reached (Entry E base retPC sec r0) 0))
      (kernelLLab (mask CtScIsCanonical.count) sec (reached (Entry E base retPC sec r0) CtScIsCanonical.count)) := by
  apply certOfAuthority good det code back sec r0 _ (fun _ h => h.start)
  rintro k hk s ⟨a, h, run⟩
  obtain ⟨reg, cur, ld⟩ := prefixFacts good det code hk h.start h.aligned run
  have setup := prefixSetup good det code hk h.start h.setup h.aligned run
  have p := physicalOfImageAt (s := seeReset s) hk cur.ready.atPC (h.image.transport reg.walk)
    setup.walk setup.ic setup.gcs setup.enc setup.zero
  exact authorityFor_cursor (E := E) cur p (fun hl => (ld hl).1)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonical
end
