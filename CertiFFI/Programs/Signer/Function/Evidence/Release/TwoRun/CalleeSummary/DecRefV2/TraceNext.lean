/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Words
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Frame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceNext
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.WriteKeep
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage

/-!
# `DecRefV2.TraceNext`: one-step invariant carry (`Inv.memNext`, `Inv.hops`, `Inv.next`) (D2617 K1)

Carries `DecRefV2.Inv` across a cycle's two hops (`Step.cycle_hops`):
- `viewAt_codeDec` / `viewAt_codeMf`: no trace store touches either code image;
- `Inv.memNext`: carries `codeDec`, `codeMf`, `rdd`, `wna`, `wr`, `nl`, `cfg`;
- `Inv.next`: carries the full `Inv e s0 (k + 1) t` from per-step GPR/SP/view/Conds/ExtraKept
  and `FgtTpidrOff` facts.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (wr)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

namespace Ent
variable {e : Ent}

private theorem wr_out_inFootX {W : BitVec 64 → Option (BitVec 8)} {va x : BitVec 64} {n : Nat}
    {f : Nat → BitVec 8} (hn : n ≤ 16) (h : ¬ InFootX va n x) : wr W va n f x = W x := by
  unfold wr
  split
  · rename_i hlt
    exfalso
    apply h
    refine ⟨(x - va).toNat, hlt, ?_⟩
    bv_omega
  · rfl

theorem stepView_out (k : Nat) (W : BitVec 64 → Option (BitVec 8)) {x : BitVec 64}
    (h : ¬ e.foot x) : e.stepView k W x = W x := by
  unfold stepView
  split
  · exact wr_out_inFootX (by decide) (fun hx => h ⟨(e.spF, 16), by simp [stores], hx⟩)
  · exact wr_out_inFootX (by decide) (fun hx => h ⟨(e.spF + 16#64, 16), by simp [stores], hx⟩)
  · exact wr_out_inFootX (by decide) (fun hx => h ⟨(e.spF + 32#64, 16), by simp [stores], hx⟩)
  · exact wr_out_inFootX (by decide) (fun hx => h ⟨(e.spF + 48#64, 16), by simp [stores], hx⟩)
  · exact wr_out_inFootX (by decide) (fun hx => h ⟨(e.pg + 24#64, 8), by simp [stores], hx⟩)
  · exact wr_out_inFootX (by decide) (fun hx => h ⟨(e.a, 8), by simp [stores], hx⟩)
  · exact wr_out_inFootX (by decide) (fun hx => h ⟨(e.pg + 16#64, 4), by simp [stores], hx⟩)
  · rfl

theorem viewAt_out (k : Nat) {x : BitVec 64} (h : ¬ e.foot x) : e.viewAt k x = e.V x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (stepView_out k _ h).trans ih

theorem viewAt_codeDec (h : e.Ok) (k i : Nat) (hi : i < decLen) :
    e.viewAt k (e.b + decEntry + BitVec.ofNat 64 i) = e.V (e.b + decEntry + BitVec.ofNat 64 i) :=
  viewAt_out k (h.codeDec i hi)

theorem viewAt_codeMf (h : e.Ok) (k i : Nat) (hi : i < mfLen) :
    e.viewAt k (e.b + mfEntry + BitVec.ofNat 64 i) = e.V (e.b + mfEntry + BitVec.ofNat 64 i) :=
  viewAt_out k (h.codeMf i hi)

end Ent

theorem codeDec_untagged {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < decLen) :
    KitMem.Untagged (e.b + decEntry + BitVec.ofNat 64 i) := by
  apply KitMem.Untagged.of_lt
  rw [dec_toNat hok i hi]
  have := hok.bLo; have := decEntry_bound; omega

theorem codeMf_untagged {e : Ent} (hok : e.Ok) (i : Nat) (hi : i < mfLen) :
    KitMem.Untagged (e.b + mfEntry + BitVec.ofNat 64 i) := by
  apply KitMem.Untagged.of_lt
  rw [mf_toNat hok i hi]
  have := hok.bLo; have := mfEntry_bound; omega

section Mem
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

/-- Memory side of `DecRefV2.Inv` carried across a cycle's two hops. -/
theorem Inv.memNext {e : Ent} {s0 s t sX : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    (h1 : Step.Hop (seeReset s) sX) (h2 : Step.Hop sX (seeReset t))
    (hv : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q) :
    Step.CodeImg (seeReset t) (e.b + decEntry) decLen decImg ∧
      Step.CodeImg (seeReset t) (e.b + mfEntry) mfLen mfImg ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t) ∧
      (∀ r ∈ e.stores, WriteNoAlias (seeReset t) r.1 r.2) ∧
      (∀ r ∈ e.stores, ∀ i < r.2,
        (el0Write? (seeReset t) (r.1 + BitVec.ofNat 64 i)).isSome) ∧
      (∀ r ∈ e.loads, ∀ i < r.2,
        IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t) (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ q, cfgAt (seeReset t) q = cfgAt (seeReset s0) q := by
  refine ⟨Step.CodeImg.keep h1 h2 (fun i hi => ?_) hI.codeDec,
    Step.CodeImg.keep h1 h2 (fun i hi => ?_) hI.codeMf, h2.rdd (h1.rdd hI.rdd),
    fun r hr => h2.wna (h1.wna (hI.wna r hr)),
    fun r hr i hi => Step.Hop.writable h2 (Step.Hop.writable h1 (hI.wr r hr i hi)),
    fun r hr i hi => CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_of_taken h2.1 h2.2
      (CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_of_taken h1.1 h1.2 (hI.nl r hr i hi)),
    fun q => (h2.2 q).trans ((h1.2 q).trans (hI.cfg q))⟩
  · rw [hv _ (codeDec_untagged hok i hi), hI.view _ (codeDec_untagged hok i hi),
      Ent.viewAt_codeDec hok, Ent.viewAt_codeDec hok] <;> exact hi
  · rw [hv _ (codeMf_untagged hok i hi), hI.view _ (codeMf_untagged hok i hi),
      Ent.viewAt_codeMf hok, Ent.viewAt_codeMf hok] <;> exact hi

end Mem

section Next
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

/-- **One step of `DecRefV2.Inv`** for any non-`mrs` step with `FormAvoidsOkPL`. -/
theorem Inv.next {e : Ent} {s0 s t : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t)
    (hg : t.regs.gpr = e.gAt (k + 1)) (hsp : t.regs.SP_EL0 = e.spAt (k + 1))
    (hvl : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (hx : SvebM1b.ExtraKept s.regs t.regs)
    (hfgt : Step.FgtTpidrOff (seeReset t).regs)
    (hv : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? t q = e.viewAt (k + 1) q)
    (hkeep : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? t q = el0ReadByte? s q)
    (hconds : Conds (k + 1) t) :
    Inv e s0 (k + 1) t := by
  obtain ⟨sX, h1, h2, -⟩ := Push.Inv.hops B hav hcyc
  have hv' : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q := fun q hq => by
    rw [Step.el0ReadByte_seeReset]; exact hv q hq
  have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? (seeReset t) q = el0ReadByte? (seeReset s0) q := fun q hq hn => by
    rw [Step.el0ReadByte_seeReset, hkeep q hq hn, ← Step.el0ReadByte_seeReset]
    exact hI.fr q hq hn
  obtain ⟨hcD, hcM, hr, hn, hw, hl, hf⟩ := Inv.memNext hok hI h1 h2 hv'
  have hA := next_agree B hav hcyc
  have htls : ArmFull.Register.TPIDR_EL0.get (seeReset t).regs = e.tls := by
    have ht1 : (seeReset t).regs.bank_BitVec_64 .TPIDR_EL0 =
        (seeReset s).regs.bank_BitVec_64 .TPIDR_EL0 := hx.2.2.2.1
    exact ht1.trans hI.tls
  have hsys : Agree sysLocs (seeReset s0).regs (seeReset t).regs :=
    CycleKeepsUser.agree_comp hI.sys (Push.agree_sys hA hx.2.2.2.1 hx.2.2.2.2)
  exact ⟨hg, hsp, fun i => (hvl i).trans (hI.vlow i), SvebM1b.extraKept_trans hI.extra hx,
    hsys, hv', hcD, hcM, hr, hn, hw, hl, hf, hfgt, htls, hconds, hfr⟩

end Next
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
