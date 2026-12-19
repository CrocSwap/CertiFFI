/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferResident
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCycles
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRestore
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferQuiet
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryQuiet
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

/-- Sufficient checks on the raw suffix, including every call window.
These checks have no non-call guard and require their own producers. -/
@[expose] def SuffixChecks (real : Type) [Sail.SailReal real] (r : LaunchRecord) (I : CardImage) (s0 : State)
    (seq : List RunStep) (ks : List LinuxK) : Prop :=
  ∀ (i0 : Nat) (e : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : BitVec 64),
      sufPrev r.main s0 seq i0 = some e → e.regs.PSTATE.EL = 0#2 →
      CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (I.base r.base) pa pb ret r.base I.img (userSide e) →
      Sealed r.base I.sealOff (userSide e) →
      let tid := r.tidOf r.main
      let leaves := fun s : State =>
        (∀ va, cardRd pa pb va → (Translate.el0ReadByte? (seeReset s) va).isSome →
          IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va)
      let resident := fun s : State =>
        (∀ va, InFc (I.base r.base) pa pb va → (Translate.el0ReadByte? s va).isSome) ∧
        (∀ j, j < 140 → (Translate.el0FetchPA? s (I.base r.base + BitVec.ofNat 64 j)).isSome)
      let clear := fun k : LinuxK =>
        (∀ va, I.F r.base va → ¬ k.lazyFree va) ∧
        (∀ a, k.rseqReg tid = some a → a.1 = r.rseqArea)
      (∀ k, SegStart r.main seq ks i0 k → HandledBlocked k tid ∧ k.threads = [tid] ∧
        clear k ∧ (∀ w, VvarByte k w → w.toNat < 2 ^ 56) ∧
        ∀ a, k.rseqReg tid = some a → a.1.toNat + 15 < 2 ^ 55 ∧
          readLE (space.content k (userSide e)) (a.1 + 8#64) 8 = some 0 ∧
          ∀ j < 8, ¬ VvarByte k (a.1 + 8#64 + BitVec.ofNat 64 j) ∧
            ¬ k.syncSet (a.1 + 8#64 + BitVec.ofNat 64 j) ∧
            ∀ t, t ≠ tid → k.owner (a.1 + 8#64 + BitVec.ofNat 64 j) ≠ some t) ∧
      (∀ i s, InWindowS r.main s0 seq i0 ret i → sufPrev r.main s0 seq i = some s →
        s.regs.PSTATE.EL = 0#2 → ¬ History.FramedSuccessor real r.main seq i0 i →
        (i0 < i → (∀ va, InFc (I.base r.base) pa pb va → I.F r.base va) →
          History.EL0Prefix r.main s0 seq i0 i →
          ∀ j st, seq[j]? = some st → st.n = r.main → st.env = false →
            ownIdx r.main seq j + 1 = i → st.kind ≠ .cycle) →
        SysCfgR s ∧ SysCfgM s ∧ leaves s ∧ (i0 < i → resident s)) ∧
      (∀ i k a l p, i0 ≤ i → InWindowS r.main s0 seq i0 ret (i+1) →
        SegEnds r.main s0 seq ks i k a l p → p.regs.PSTATE.EL = 0#2 →
        (k ≠ l ∨ p.mem ≠ a.mem →
          (¬ History.OnlyCycles r.main seq i0 i → clear k) ∧ (∀ w, VvarByte k w → InRange r.vvar vvarLen w)) ∧
        (p.mem ≠ a.mem → DataMemoryBacked (seeReset p) ∧
        IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset p) ∧ leaves p ∧ resident p))

/-- B1 uses only the signal, thread, rseq and lazy-free checks. B2 checks
the entry and uncovered states. For covered prefixes of own cycles and
direct restores, recheck B2 at every restore and propagate through return. B3 reuses B2's register fields and
requires fresh memory checks only if the physical memory changed.
ViewKept needs exclusions only if the kernel record or memory changed.
On a cycle prefix, B1 already supplies registration and lazy-free exclusions. -/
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
          History.EL0Prefix r.main s0 seq i0 i →
          ∀ j st, seq[j]? = some st → st.n = r.main → st.env = false →
            ownIdx r.main seq j + 1 = i → st.kind ≠ .cycle)) := by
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
  have entryQuiet (k : LinuxK) (seg : SegStart r.main seq ks i0 k) :
      LinuxQuiet (r.tidOf r.main) (I.F r.base) k (userSide e) ∧ RseqCsIsolated (r.tidOf r.main) k := by
    obtain ⟨signals, single, ⟨lazy, area⟩, low, reg⟩ := start k seg
    exact ⟨⟨signals, single, fun a ha => ⟨(reg a ha).2.1, exclude k area a ha⟩,
      fun a ha _ hj => (rseq_byte_bound (reg a ha).1 hj).1, lazy⟩,
      rseqCsIsolated_of_low low (fun a ha _ hj => (rseq_byte_bound (reg a ha).1 hj).2)
        (fun a ha => (reg a ha).2.2)⟩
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
    obtain ⟨other, mapped⟩ := kernel change
    let clear := fun b : LinuxK =>
      (∀ va, I.F r.base va → ¬ b.lazyFree va) ∧
      (∀ a, b.rseqReg (r.tidOf r.main) = some a → a.1 = r.rseqArea)
    have good : clear k := by
      by_cases cycles : History.OnlyCycles r.main seq i0 i
      · refine History.kernel_at_segStart (Q := clear) run lo cycles
          (fun b hb => (start b hb).2.2.1) ?_ (History.segEnds_positions run.2.2.2.2.1 ends).1
        intro b c reg sub h
        exact ⟨fun va hv hz => h.1 va hv (sub va hz), fun a ha => h.2 a (reg.symm.trans ha)⟩
      · exact other cycles
    obtain ⟨lazy, area⟩ := good
    exact ⟨lazy, exclude k area, fun v hv w hw alias => (foot v hv).2.1 ⟨w, alias, mapped w hw⟩⟩
  have initial (i s) (win : InWindowS r.main s0 seq i0 ret i)
      (hs : sufPrev r.main s0 seq i = some s) (he : s.regs.PSTATE.EL = 0#2)
      (gap : ¬ History.FramedSuccessor Rat r.main seq i0 i) := by
    by_cases good : i0 < i ∧ (∀ va, InFc (I.base r.base) pa pb va → I.F r.base va) ∧
        History.EL0Prefix r.main s0 seq i0 i
    · obtain ⟨_, covered, levels⟩ := good
      have entrySys := fallback i0 e ⟨Nat.le_refl _, by intros; omega⟩ prev el
        (fun h => Nat.lt_irrefl _ h.1) (by omega)
      have body := EntryTransfer.body_of_entry entry entrySys.1
      let live := fun (b : LinuxK) (u : State) =>
        EntryTransfer.BodyAt (I.base r.base) pa pb ret u ∧
        LinuxQuiet (r.tidOf r.main) (I.F r.base) b (userSide u) ∧ RseqCsIsolated (r.tidOf r.main) b
      refine (History.cycle_prefix (live := live) run view prev
        ⟨entrySys, fun b hb => ⟨body, entryQuiet b hb⟩⟩ ?_ i s win levels hs he).1
      intro m k a l b j st lo w pos ends chain hj hn he idx _ _ action pre post prior active
      obtain ⟨old, quiet, iso⟩ := active
      obtain ⟨q, isolated⟩ := quiet_envChain chain quiet iso
      obtain ⟨sys, res, kept⟩ := advance m k a l st.pre lo w ends pre (by
        intro t _ ht _
        cases Option.some.inj (pos.symm.trans ht)
        exact prior)
      have before := EntryTransfer.body_at_pre old chain covered kept res sys
      rcases action with ⟨cycle, same⟩ | ⟨atomic, t, enter, event⟩
      · subst b
        have rawCycle := sail j st cycle
        obtain ⟨after, next⟩ := EntryTransfer.body_after_sail before sys res rawCycle post
        exact ⟨after, next.imp_left fun h =>
          ⟨h, EntryTransfer.body_quiet_sail before q rawCycle post, isolated⟩⟩
      have irq := EntryTransfer.body_irq before enter
      obtain ⟨saved, quietPost, isoPost⟩ := History.quiet_resume
        (EntryTransfer.body_quiet_irq before q enter) isolated irq.2 event
      have other := History.no_cycle_at hj hn he atomic
      have raw : sufPrev r.main s0 seq (m+1) = some st.post := by
        have h := History.post_at_ownIdx hj hn he
        rwa [idx] at h
      have gap' : ¬ History.FramedSuccessor Rat r.main seq i0 (m+1) := by
        rintro ⟨_, n, u, hu, main, own, kind, ord, _⟩
        exact other n u hu main own ((Nat.succ.inj ord).trans idx.symm) kind
      have after := fallback (m+1) st.post w raw post gap'
        (fun _ _ _ n u hu main own ord => other n u hu main own ((Nat.succ.inj ord).trans idx.symm))
      exact ⟨after, .inl ⟨EntryTransfer.body_at_restore before enter covered saved after.2 after.1,
        quietPost, isoPost⟩⟩
    · exact fallback i s win hs he gap (fun lt cover levels => absurd ⟨lt, cover, levels⟩ good)
  have prior := History.window_by_frame run view initial (by
    intro i k a l p lo win ends he ih
    obtain ⟨sys, res, _⟩ := advance i k a l p lo win ends he ih
    exact ⟨sys, res⟩)
  refine ⟨entryQuiet, prior, ?_⟩
  · intro i k a l p lo win ends he
    exact advance i k a l p lo win ends he (prior i)

end CertiFFI.Programs.Signer.Runtime.T3
end
