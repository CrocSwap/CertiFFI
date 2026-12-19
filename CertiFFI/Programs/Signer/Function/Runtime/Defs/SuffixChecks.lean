/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryFrame
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCycles
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsImage
public import CertiFFI.Programs.Signer.Function.Card.ContractRepackProofs
public import CertiFFI.Programs.Signer.Function.Deploy.Contract
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EnvQuiet
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardClosedDefs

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

end CertiFFI.Programs.Signer.Runtime.T3
end
