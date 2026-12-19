/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Trace
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Frame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.WriteKeep
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceNext
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameHop
/-!
# `Release.Function.IsCanonical.TraceNext`: the early exit's invariant across a cycle (D2496 Ph1)

`code_low`, `code_untagged`: the code addresses are low and untagged. `Inv.memNext`: the memory
side of the invariant carries across a cycle's two hops. `Inv.hops`, `Inv.next`: from the
register side of the next index (GPRs, `SP_EL0`, the thread registers kept, the view, the frame
and the `b.eq` condition), `Inv (k + 1)` at the cycle's end state.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option autoImplicit false

/-- The code addresses are low. -/
theorem code_low (e : Ent) (h : e.Ok) (i : Nat) (hi : i < codeLen) :
    (e.pc0 + BitVec.ofNat 64 i).getLsbD 55 = false := by
  apply Push.bit55_of_lt
  have eb := e.pc0_bound h
  rw [e.pc0_add_toNat h (Nat.le_of_lt hi)]
  omega

/-- The code addresses are untagged (D2473). -/
theorem code_untagged (e : Ent) (h : e.Ok) (i : Nat) (hi : i < codeLen) :
    KitMem.Untagged (e.pc0 + BitVec.ofNat 64 i) := by
  unfold KitMem.Untagged
  have eb := e.pc0_bound h
  rw [e.pc0_add_toNat h (Nat.le_of_lt hi)]
  omega

section Mem
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

/-- **The memory side of the invariant carries across a cycle's two hops.** -/
theorem Inv.memNext {e : Ent} {s0 s t sX : State} {k : Nat} (hI : Inv e s0 k s)
    (h1 : Step.Hop (seeReset s) sX) (h2 : Step.Hop sX (seeReset t))
    (hv : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q) (hok : e.Ok) :
    Step.CodeImg (seeReset t) e.pc0 codeLen img ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset t) ∧
      (∀ r ∈ e.stores, WriteNoAlias (seeReset t) r.1 r.2) ∧
      (∀ r ∈ e.stores, ∀ i < r.2,
        (el0Write? (seeReset t) (r.1 + BitVec.ofNat 64 i)).isSome) ∧
      (∀ r ∈ e.loads, ∀ i < r.2, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t)
        (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ q, cfgAt (seeReset t) q = cfgAt (seeReset s0) q := by
  refine ⟨Step.CodeImg.keep h1 h2 (fun i hi => ?_) hI.code, h2.rdd (h1.rdd hI.rdd),
    fun r hr => h2.wna (h1.wna (hI.wna r hr)),
    fun r hr i hi => Step.Hop.writable h2 (Step.Hop.writable h1 (hI.wr r hr i hi)),
    fun r hr i hi => CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_of_taken h2.1 h2.2
      (CertiFFI.Card.Rules.Release.Export.SvebLeafFlags.normalLeaf_of_taken h1.1 h1.2 (hI.nl r hr i hi)),
    fun q => (h2.2 q).trans ((h1.2 q).trans (hI.cfg q))⟩
  rw [hv _ (code_untagged e hok i hi), hI.view _ (code_untagged e hok i hi)]
  rfl

end Mem

section Next
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

omit [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts] in
theorem Inv.hops {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    {sF : State} (B : Start real inv s c acc w sF)
    (raw : Agree rebuildLocs (seeReset s).regs t.regs)
    (hcyc : UserCycle real inv s t) :
    ∃ sX, Step.Hop (seeReset s) sX ∧ Step.Hop sX (seeReset t) ∧
      ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
  obtain ⟨-, sX, h1, h2⟩ := Step.hops_of_frame B raw hcyc
  refine ⟨sX, h1, h2, fun q => ?_⟩
  rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
  exact (h2.2 q).trans (h1.2 q)

/-- **`Inv (k + 1)` at the cycle's end state** from its register side. -/
theorem Inv.next {e : Ent} {s0 s t : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (raw : Agree rebuildLocs (seeReset s).regs t.regs)
    (hcyc : UserCycle real inv s t)
    (hg : t.regs.gpr = e.gAt (k + 1)) (hsp : t.regs.SP_EL0 = e.spAt (k + 1))
    (ht : t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0)
    (hr : t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0)
    (hv : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? t q = e.viewAt (k + 1) q)
    (hkeep : ∀ q : BitVec 64, q.getLsbD 55 = false →
      (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) → el0ReadByte? t q = el0ReadByte? s q)
    (hne : k + 1 = 12 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 t.regs.PSTATE = false) :
    Inv e s0 (k + 1) t := by
  obtain ⟨sX, h1, h2, -⟩ := Inv.hops B raw hcyc
  have hv' : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q := fun q hq => by
    rw [Step.el0ReadByte_seeReset]; exact hv q hq
  have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false →
      (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? (seeReset t) q = el0ReadByte? (seeReset s0) q := fun q hq hn => by
    rw [Step.el0ReadByte_seeReset, hkeep q hq hn, ← Step.el0ReadByte_seeReset]
    exact hI.fr q hq hn
  obtain ⟨hc, hd, hn, hw, hl, hf⟩ := Inv.memNext hI h1 h2 hv' hok
  have hA := agree_comp raw (agree_seeReset see_rebuildLocs t)
  exact ⟨hg, hsp, agree_comp hI.sys (Push.agree_sys hA ht hr), hv', hc, hd, hn, hw, hl, hf, hne,
    hfr⟩

end Next

end CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
