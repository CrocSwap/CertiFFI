/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceMem
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.InterruptView
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
/-!
# `Release.TwoRun.CalleeSummary.Push.TraceNext`: one step of the trace invariant (D2309 C1)

`Inv.hops`: a cycle from a rebuild `Start` is two hops (`Step.cycle_hops`), so the configuration
is kept from the cycle start (the per-word step lemmas' `hcfg`). `Inv.next`: the invariant at
`k + 1` from the invariant at `k` and the step's own facts (GPRs, `SP_EL0`, vector halves,
`ExtraKept`, the next view, the branch conditions). The memory side comes from
`Inv.memNext` and `sysLocs` from `S3Rebuild.next_agree` with the TLS registers.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option autoImplicit false

/-- A bank register with equal values agrees. -/
theorem agree_bank64 {A B : Regs} (k : Bank_BitVec_64)
    (h : B.bank_BitVec_64 k = A.bank_BitVec_64 k) : Agree [.bBitVec_64 k] A B := by
  intro l hl
  rw [List.mem_singleton] at hl
  subst hl
  show { B with bank_BitVec_64 := RegMap.set B.bank_BitVec_64 k (A.bank_BitVec_64 k) } = B
  rw [← h]
  have : RegMap.set B.bank_BitVec_64 k (B.bank_BitVec_64 k) = B.bank_BitVec_64 := by
    funext k'
    show (if k' = k then _ else _) = _
    split <;> simp_all
  rw [this]

/-- `sysLocs` agreement from `rebuildLocs` and the two TLS registers. -/
theorem agree_sys {A B : Regs} (h : Agree S3RebuildCfg.rebuildLocs A B)
    (h1 : B.bank_BitVec_64 .TPIDR_EL0 = A.bank_BitVec_64 .TPIDR_EL0)
    (h2 : B.bank_BitVec_64 .TPIDRRO_EL0 = A.bank_BitVec_64 .TPIDRRO_EL0) :
    Agree sysLocs A B := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h l hl
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact agree_bank64 _ h1 _ (List.mem_singleton.mpr rfl)
    · rcases List.mem_singleton.mp hl with rfl
      exact agree_bank64 _ h2 _ (List.mem_singleton.mpr rfl)

section Next
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

/-- **The cycle's two hops** and the configuration kept to the end state. -/
theorem Inv.hops {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) :
    ∃ sX, Step.Hop (seeReset s) sX ∧ Step.Hop sX (seeReset t) ∧
      ∀ q, cfgAt t q = cfgAt (seeReset s) q := by
  obtain ⟨sX, h1, h2⟩ := Step.cycle_hops B hav hcyc
  refine ⟨sX, h1, h2, fun q => ?_⟩
  rw [← IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset t q]
  exact (h2.2 q).trans (h1.2 q)

/-- **One step of the trace invariant.** -/
theorem Inv.next {e : Ent} {s0 s t : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t)
    (hg : t.regs.gpr = e.gAt (k + 1)) (hsp : t.regs.SP_EL0 = e.spAt (k + 1))
    (hvl : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128)
    (hx : SvebM1b.ExtraKept s.regs t.regs)
    (hv : ∀ q : BitVec 64, KitMem.Untagged q → el0ReadByte? t q = e.viewAt (k + 1) q)
    (hkeep : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? t q = el0ReadByte? s q)
    (hls : k + 1 = 7 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 t.regs.PSTATE = true)
    (heq : k + 1 = 10 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 t.regs.PSTATE = true) :
    Inv e s0 (k + 1) t := by
  obtain ⟨sX, h1, h2, -⟩ := Inv.hops B hav hcyc
  have hv' : ∀ q : BitVec 64, KitMem.Untagged q →
      el0ReadByte? (seeReset t) q = e.viewAt (k + 1) q := fun q hq => by
    rw [Step.el0ReadByte_seeReset]; exact hv q hq
  have hfr : ∀ q : BitVec 64, q.getLsbD 55 = false → (∀ r ∈ e.stores, ¬ KitMem.InFoot r.1 r.2 q) →
      el0ReadByte? (seeReset t) q = el0ReadByte? (seeReset s0) q := fun q hq hn => by
    rw [Step.el0ReadByte_seeReset, hkeep q hq hn, ← Step.el0ReadByte_seeReset]
    exact hI.fr q hq hn
  obtain ⟨hc, hr, hn, hw, hl, hf⟩ := Inv.memNext hok hI h1 h2 hv'
  have hA := next_agree B hav hcyc
  exact ⟨hg, hsp, fun i => (hvl i).trans (hI.vlow i), SvebM1b.extraKept_trans hI.extra hx,
    agree_comp hI.sys (agree_sys hA hx.2.2.2.1 hx.2.2.2.2), hv', hc, hr, hn, hw, hl, hf, hls,
    heq, hfr⟩

end Next
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
