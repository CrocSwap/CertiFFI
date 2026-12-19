/- SPDX-License-Identifier: Apache-2.0 -/
module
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

end CertiFFI.Programs.Signer.Runtime.T3
