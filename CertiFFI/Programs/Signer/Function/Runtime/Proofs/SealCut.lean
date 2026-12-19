/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryCut
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealPos
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealTransfer
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealEnvironment
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.StartSealL
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.RunTrust

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.UserView.Abi (View read64)

/-- Assemble the launch-bound hit on H's exact prefix and suffix. Check the
maximum address and the map against one partial dump. The assumed input bytes
must be present at s0, even when an entry was never touched by the program. -/
theorem start_of_dump {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {I : CardImage} {entryPC : VA} {AtLaunch : LinuxK → State → Prop}
    {x : RealRun} {s0 : State} {kS k0 : LinuxK} {ys : List State} {ksp : List LinuxK}
    {seq : List RunStep} {ks : List LinuxK} {bits : Nat} {v : View}
    (lower : SealFacts.minBits ≤ bits) (upper : bits ≤ SealFacts.maxBits)
    (width : read64 v (r.base + BitVec.ofNat 64 SealFacts.maxAddressOff) =
      some (BitVec.ofNat 64 (2 ^ bits)))
    (bytes : ∀ a b, v.mem a = some b → (userSide s0).mem a = some b)
    (scan : Scan.check (layout r bits) v (userSide s0).regs.tlsRW = true)
    (hk : SealedK sealLauncher (r.tidOf r.main) kS)
    (hp : PrefixView r.os Rat D r.tidOf r.main x s0 k0 ys ksp)
    (last : ksp.getLast? = some kS)
    (len : ys.length + (threadStates seq r.main).length = (x.states r.main).length)
    (before : ∀ i s, i < ys.length → prevState x r.main ys i = some s →
      ¬ Sealed r.base I.sealOff (userSide s))
    (pin : LaunchPin r.vvar r.vdso r.fa r.main entryPC AtLaunch x k0 ys ksp)
    (body : TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (I.F r.base) (I.base r.base)
      r.base I.img I.sealOff s0 seq ks) :
    dimensions r bits s0 ∧
      StartSealL r.vvar r.vdso r.fa Rat D r.tidOf r.main (I.F r.base) (I.base r.base)
        r.base I.img I.sealOff (SealedK sealLauncher (r.tidOf r.main)) (layout r bits)
        entryPC AtLaunch x s0 kS seq ks := by
  refine ⟨⟨lower, upper, ?_⟩, startSealL_of hk (Scan.allocation_of_dump bytes scan)
    ⟨k0, ys, ksp, hp, last, len, before, pin⟩ body⟩
  exact Scan.word_of_dump (t := CertiFFI.Card.OS.Standard.abiView (userSide s0)) bytes width

open CertiFFI.Card.OS.MemLink OSWitness.Deploy.MemLink

/-- A/K at H7. The raw cycle selects both lists, the observation selects
the state, and the indexed kernel record is used on both sides of the cut.
The guard, launch evidence, memory and post-seal behavior are still inputs. -/
theorem start_at_hit {r : LaunchRecord} {D : DeploymentConstraints r.os}
    {I : CardImage} {entryPC : VA} {AtLaunch : LinuxK → State → Prop}
    {x : RealRun} {k0 kS kf : LinuxK} {seq : List RunStep} {ks : List LinuxK}
    {P : CycleProj} {n j : Nat} {t : RunStep} {c : CycleObs} {bits : Nat} {v : View}
    (launch : OSWitness.Deploy.LaunchK r.os r.tidOf r.main x k0)
    (run : SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k0 seq ks)
    (sail : ∀ i st, Recorded P x seq i st → SailCycleV42 Rat st.pre st.post)
    (states : (threadStates seq r.main).map userSide = (x.states r.main).map userSide)
    (last : ks.getLast? = some kf) (out : r.os.Output kf = x.output)
    (hj : seq[j]? = some t) (kind : t.kind = .cycle) (idx : cycleIdx seq j = n)
    (hit : sealPos P (I.sealRet r.base) x = some n)
    (obs : P.obs x n = some c) (hk : ks[j]? = some kS)
    (cut : SegStart r.main (seq.take j) (ks.take (j + 1)) (ownIdx r.main seq j) kS)
    (endpoint : prevState x r.main (threadStates (seq.take j) r.main)
      (threadStates (seq.take j) r.main).length = some c.start)
    (lower : SealFacts.minBits ≤ bits) (upper : bits ≤ SealFacts.maxBits)
    (width : read64 v (r.base + BitVec.ofNat 64 SealFacts.maxAddressOff) =
      some (BitVec.ofNat 64 (2 ^ bits)))
    (bytes : ∀ a b, v.mem a = some b → (userSide c.start).mem a = some b)
    (scan : Scan.check (layout r bits) v (userSide c.start).regs.tlsRW = true)
    (hseal : SealedK sealLauncher (r.tidOf r.main) kS)
    (before : ∀ i s, i < (threadStates (seq.take j) r.main).length →
      prevState x r.main (threadStates (seq.take j) r.main) i = some s →
      ¬ Sealed r.base I.sealOff (userSide s))
    (pin : ∀ kp, LaunchPin r.vvar r.vdso r.fa r.main entryPC AtLaunch x k0
      (threadStates (seq.take j) r.main) kp)
    (body : TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (I.F r.base) (I.base r.base)
      r.base I.img I.sealOff c.start (seq.drop j) (ks.drop j)) :
    c.pc = I.sealRet r.base ∧ dimensions r bits c.start ∧
    StartSealL r.vvar r.vdso r.fa Rat D r.tidOf r.main (I.F r.base) (I.base r.base)
      r.base I.img I.sealOff (SealedK sealLauncher (r.tidOf r.main)) (layout r bits)
      entryPC AtLaunch x c.start kS (seq.drop j) (ks.drop j) ∧
    SeqRunKFromWith r.os Rat D r.tidOf (RecordedFrom P x n) r.main c.start kS
      (seq.drop j) (ks.drop j) ∧
    (threadStates (seq.drop j) r.main).map userSide <:+ (x.states r.main).map userSide ∧
    (ks.drop j).getLast? = some kf ∧ r.os.Output kf = x.output ∧
    ∃ vs, SuffixViewAt r.os Rat D r.tidOf r.main x c.start kS (seq.drop j) (ks.drop j) vs := by
  obtain ⟨d, hd, pc⟩ := (sealPos_eq_some_iff.mp hit).1
  have eq := Option.some.inj (obs.symm.trans hd)
  obtain ⟨kp, vs, pre, join, len, suffix, view, final, output⟩ :=
    History.views_at_cycle launch run sail states last out hj kind idx obs hk cut endpoint
  obtain ⟨dims, start⟩ := start_of_dump (r := r) (I := I) lower upper width bytes scan hseal
    pre join len before (pin kp) body
  exact ⟨(congrArg CycleObs.pc eq).trans pc, dims, start, suffix,
    (History.suffixOutput (O := r.os) states hk last out).1, final, output, vs, view⟩

end CertiFFI.Programs.Signer.Runtime.T3
