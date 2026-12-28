/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferRaw

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open Sail IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export
open S3Rebuild S3RebuildCfg CycleKeepsUserSplitPL CycleKeepsUserSplitPT
open OSWitness.Standard OSWitness.Contract OSWitness.Machine OSWitness.Linux
open OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false

/-- An own cycle inside the window, indexed by its successor. The start
and the cycle must use the same pre-state and inventory. -/
@[expose] def FramedSuccessor (real : Type) [SailReal real]
    (main : Nat) (seq : List RunStep) (i0 i : Nat) : Prop :=
  i0 < i ∧ ∃ (j : Nat) (st : RunStep), seq[j]? = some st ∧ st.n = main ∧ st.env = false ∧
    st.kind = .cycle ∧ ownIdx main seq j + 1 = i ∧
    ∃ (inv : InventoryWitnesses) (c : Translate.Cfg) (acc : AccessDescriptor) (w : BitVec 32)
      (sF : State), Start real inv st.pre c acc w sF ∧
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w ∧ UserCycle real inv st.pre st.post

/-- At the window entry, after a non-cycle, or when frame coverage is
missing, retain the independent B2 checks. On a covered cycle use B2 at
the predecessor to derive B3 and then the next B2, in that order. -/
theorem window_by_frame {vvar vdso : OSWitness.Machine.VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    {real : Type} [SailReal real] [SailReal.Laws real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
    {tidOf : Nat → Nat} {main i0 : Nat} {x : RealRun} {s0 : State} {kS : LinuxK}
    {seq : List RunStep} {raw vs : List LinuxK} {cyc : List RunStep → Nat → RunStep → Prop}
    {base pa pb ret : BitVec 64}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq raw)
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq raw vs)
    (initial : ∀ i s, InWindowS main s0 seq i0 ret i → sufPrev main s0 seq i = some s →
      s.regs.PSTATE.EL = 0#2 → ¬ FramedSuccessor real main seq i0 i →
      CardEntryS base pa pb s ∧ ResidentX base pa pb s)
    (advance : ∀ i k a l p, i0 ≤ i → InWindowS main s0 seq i0 ret (i+1) →
      SegEnds main s0 seq raw i k a l p → p.regs.PSTATE.EL = 0#2 →
      (∀ s, InWindowS main s0 seq i0 ret i → sufPrev main s0 seq i = some s →
        s.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s ∧ ResidentX base pa pb s) →
      CardEntryS base pa pb p ∧ ResidentX base pa pb p) :
    ∀ i s, InWindowS main s0 seq i0 ret i → sufPrev main s0 seq i = some s →
      s.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s ∧ ResidentX base pa pb s := by
  intro i
  induction i with
  | zero =>
    intro s win pos el
    exact initial 0 s win pos el (fun h => Nat.not_lt_zero _ h.1)
  | succ i ih =>
    intro t win pos el
    by_cases framed : FramedSuccessor real main seq i0 (i+1)
    · obtain ⟨lt, j, st, hj, mainStep, own, kind, idx, inv, c, acc, w, sF, start, avoid, step⟩ :=
        framed
      obtain ⟨m, u, a, k, l, _, hm, hn, he, ord, post, _, _, _, _, _, ends, _, _⟩ :=
        EntryTransfer.prior_action run view pos el
      have eq := ownIdx_unique hj mainStep own hm hn he ((Nat.succ.inj idx).trans ord.symm)
      subst m
      cases Option.some.inj (hj.symm.trans hm)
      subst t
      have pre := (run.2.2.2.2.2.2.2 j st hj kind).1
      obtain ⟨entry, res⟩ := advance i k a l st.pre (by omega) win ends pre ih
      exact EntryTransfer.after_frame_resident entry res start avoid step
    · exact initial (i+1) t win pos el framed

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
