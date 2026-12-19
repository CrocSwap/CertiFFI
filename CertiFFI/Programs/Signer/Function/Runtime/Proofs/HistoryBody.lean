/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SuffixChecks
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCycles
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistorySame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsImage
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.RseqBounds

/-! Unconditional card windows on the exact suffix. This reduction has no
non-call guard. Every input below still needs its own run-level producer. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.ContractRepack
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- B1 uses only the signal, thread, rseq and lazy-free checks. B2 checks
the entry and uncovered states. For covered prefixes of own cycles,
entry and B3 propagate the body through the return. B3 reuses B2's register fields and
requires fresh memory checks only if the physical memory changed.
ViewKept needs exclusions only if the kernel record or memory changed. -/
theorem body_of_suffix
    {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {I : CardImage} {s0 : State} {kS : LinuxK} {x : RealRun}
    {seq : List RunStep} {ks vs : List LinuxK}
    {cyc : List RunStep → Nat → RunStep → Prop}
    (run : SeqRunKFromWith r.os Rat D r.tidOf cyc r.main s0 kS seq ks)
    (view : SuffixViewAt r.os Rat D r.tidOf r.main x s0 kS seq ks vs)
    (sail : ∀ j st, cyc seq j st → SailCycleV42 Rat st.pre st.post)
    (foot : ∀ va, I.F r.base va → SignerFootprint r va)
    (facts : SuffixChecks Rat r I s0 seq ks) :
    TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (I.F r.base) (I.base r.base)
      r.base I.img I.sealOff s0 seq ks := by
  intro i0 e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret prev el entry sealed
  obtain ⟨start, current, action⟩ :=
    facts i0 e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret prev el entry sealed
  have fallback (i s) (win : InWindowS r.main s0 seq i0 ret i)
      (hs : sufPrev r.main s0 seq i = some s) (he : s.regs.PSTATE.EL = 0#2)
      (gap : ¬ History.FramedSuccessor Rat r.main seq i0 i)
      (miss : (i0 < i → (∀ va, InFc (I.base r.base) pa pb va → I.F r.base va) →
          ¬ History.OnlyCycles r.main seq i0 i)) := by
    obtain ⟨regs, mem, leaf, later⟩ := current i s win hs he gap miss
    have sys : CardEntryS (I.base r.base) pa pb s :=
      cardEntryS_of_fields regs mem leaf (EntryTransfer.walks_of_ram mem.dataBacked _)
    have res : ResidentX (I.base r.base) pa pb s := by
      rcases Nat.eq_or_lt_of_le win.1 with rfl | lt
      · cases Option.some.inj (prev.symm.trans hs)
        exact EntryTransfer.resident_of_entry entry
      · exact later lt
    exact And.intro sys res
  have exclude (k : LinuxK) (area : ∀ a, k.rseqReg (r.tidOf r.main) = some a → a.1 = r.rseqArea)
      (a) (ha : k.rseqReg (r.tidOf r.main) = some a) (v) (hv : I.F r.base v) :
      ¬ InBuffersT (linuxRseq a.1).kernelFields v := by
    rw [area a ha]
    rintro ⟨w, hw, alias⟩
    exact (foot v hv).2.2 ⟨w, alias, hw⟩
  have advance (i k a l p) (lo : i0 ≤ i) (win : InWindowS r.main s0 seq i0 ret (i+1))
      (ends : SegEnds r.main s0 seq ks i k a l p) (he : p.regs.PSTATE.EL = 0#2)
      (prior : ∀ s, InWindowS r.main s0 seq i0 ret i → sufPrev r.main s0 seq i = some s →
        s.regs.PSTATE.EL = 0#2 → CardEntryS (I.base r.base) pa pb s ∧ ResidentX (I.base r.base) pa pb s) :
      CardEntryS (I.base r.base) pa pb p ∧ ResidentX (I.base r.base) pa pb p ∧
      ViewKept r.os (I.F r.base) k (userSide a) l (userSide p) := by
    obtain ⟨kernel, changed⟩ := action i k a l p lo win ends he
    obtain ⟨ram, rdd, ranges⟩ :=
      History.segEnds_memory view run.2.2.2.2.1 prior lo win ends he changed
    refine History.segEnds_predT run view (fun s w h el0 => (prior s w h el0).1) lo win ends ?_
      ram rdd (fun j hj h => ranges.1 _ ⟨j, hj, .inl rfl⟩ h)
      (fun j hj h => ranges.1 _ ⟨j, hj, .inr rfl⟩ h)
      ranges.2 he
    intro change
    obtain ⟨⟨lazy, area⟩, mapped⟩ := kernel change
    exact ⟨lazy, exclude k area, fun v hv w hw alias => (foot v hv).2.1 ⟨w, alias, mapped w hw⟩⟩
  have initial (i s) (win : InWindowS r.main s0 seq i0 ret i)
      (hs : sufPrev r.main s0 seq i = some s) (he : s.regs.PSTATE.EL = 0#2)
      (gap : ¬ History.FramedSuccessor Rat r.main seq i0 i) := by
    by_cases good : i0 < i ∧ (∀ va, InFc (I.base r.base) pa pb va → I.F r.base va) ∧
        History.OnlyCycles r.main seq i0 i
    · obtain ⟨_, covered, cycles⟩ := good
      have entrySys := fallback i0 e ⟨Nat.le_refl _, by intros; omega⟩ prev el
        (fun h => Nat.lt_irrefl _ h.1) (by omega)
      have body := EntryTransfer.body_of_entry entry entrySys.1
      refine (History.cycle_prefix run view prev ⟨entrySys, body⟩ ?_ i s win cycles hs he).1
      intro m k a l j st lo w pos ends chain action pre post prior live
      obtain ⟨sys, res, kept⟩ := advance m k a l st.pre lo w ends pre (by
        intro t _ ht _
        cases Option.some.inj (pos.symm.trans ht)
        exact prior)
      exact EntryTransfer.body_after_sail
        (EntryTransfer.body_at_pre live chain covered kept res sys)
        sys res (sail j st action) post
    · exact fallback i s win hs he gap (fun lt cover cycles => good ⟨lt, cover, cycles⟩)
  have prior := History.window_by_frame run view initial (by
    intro i k a l p lo win ends he ih
    obtain ⟨sys, res, _⟩ := advance i k a l p lo win ends he ih
    exact ⟨sys, res⟩)
  refine ⟨?_, prior, ?_⟩
  · intro k seg
    obtain ⟨signals, single, ⟨lazy, area⟩, low, reg⟩ := start k seg
    exact ⟨⟨signals, single, fun a ha => ⟨(reg a ha).2.1, exclude k area a ha⟩,
      fun a ha _ hj => (rseq_byte_bound (reg a ha).1 hj).1, lazy⟩,
      rseqCsIsolated_of_low low (fun a ha _ hj => (rseq_byte_bound (reg a ha).1 hj).2)
        (fun a ha => (reg a ha).2.2)⟩
  · intro i k a l p lo win ends he
    exact advance i k a l p lo win ends he (prior i)

end CertiFFI.Programs.Signer.Runtime.T3
end
