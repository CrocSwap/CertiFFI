/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.T3N.Kernel
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Launch

/-!
# Joint consistency on a singleton deployment, never-seal arm only

`OSWitness.Machine.RealRun` (Machine/MultiCore.lean) stores finite lists
of states and output bytes. It imposes no exit condition. Admission is a
separate predicate: `OSWitness.Deploy.DeploymentConstraints.Executes`
(Deploy/Interface.lean) is a parameter, preserved by
`OSWitness.Deploy.V1.v1Deploy_executes` (Deploy/V1.lean). There is no
general premise that this predicate is closed under finite prefixes.

Here the predicate admits exactly the constructed record. Its observation
ends after three cycles with an unchanged terminal environment and empty
output. No exit, setup failure or kill is exhibited. Applying a safety
claim about actual executions to this prefix would require independent
admission of the prefix and a justification that the claim applies to it.
-/
public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Generic.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

open IsaWitness.Release.Export.T3NLaunch
open CertiFFI.Generic.Card.T3N

/-- Joint consistency on a singleton deployment, never-seal arm only.
For arbitrary remaining setup parameters, `C2At` uses exactly the run
stopped after three cycles. As explained above, `v1Deploy_executes` leaves
admission to the caller. This witness does not establish prefix closure,
admission by the actual deployment, or the sealed arm of a joint witness. -/
theorem never_exists (params : Setup) :
    let a := { params with r := { params.r with
      fa := CertiFFI.Generic.Deploy.Seccomp.seccompFa
      base := entry - BitVec.ofNat 64 Facts.entryOff } }
    let st := CertiFFI.Generic.Abi.imageStored hexByteAt a.r.base SignerImage.segments
    let k := k0 st (a.r.tidOf a.r.main)
    ∃ n : Never, n.OK a ∧ C2At a.r.os (a.deploy (· = n.run a)) a.chip (n.proj a) ∧
      (∀ c ∈ n.obs, c.trace.singleThreaded ∧
        ∃ pa va, Sail.ConcurrencyInterfaceV1.Event.memRead pa 4 (some va)
          (.AK_ifetch ()) false ∈ c.trace.log) ∧ n.launch = launch ∧ n.k = k ∧
      n.obs.length = 3 ∧
      sealPos (n.proj a) (a.image.sealRet a.r.base) (n.run a) = none ∧
      ∀ i < 4, ∃ p, prevState (n.run a) a.r.main ((n.run a).states a.r.main) i = some p ∧
        ¬ Sealed a.r.base Facts.sealOff (userSide p) := by
  intro a st k
  apply never_launch a k rfl (launchCfgK_k0 a.path a.fp st (a.r.tidOf a.r.main))
    rfl rfl (init_k0 a.r.vvar a.r.vdso a.r.fa st (a.r.tidOf a.r.main))
  intro u v t _ _ _
  refine ⟨k,t,([],[]),?_,output_k0 a.r.vvar a.r.vdso a.r.fa st (a.r.tidOf a.r.main)⟩
  exact envChain_k0 a.r.vvar a.r.vdso a.r.fa a.path a.fp _ _ _ _ st (a.r.tidOf a.r.main) t
/-- Closed satisfiability check. The sample layout combines linuxmap and rseq
metadata from separate records. This does not assert a replay of either run. -/
theorem never_witness :
    ∃ (a : Setup) (n : Never), n.OK a ∧ C2At a.r.os (a.deploy (· = n.run a)) a.chip (n.proj a) ∧
      (∀ c ∈ n.obs, c.trace.singleThreaded ∧
        ∃ pa va, Sail.ConcurrencyInterfaceV1.Event.memRead pa 4 (some va)
          (.AK_ifetch ()) false ∈ c.trace.log) ∧ n.launch = launch ∧
      n.obs.length = 3 ∧
      sealPos (n.proj a) (a.image.sealRet a.r.base) (n.run a) = none ∧
      ∀ i < 4, ∃ p, prevState (n.run a) a.r.main ((n.run a).states a.r.main) i = some p ∧
        ¬ Sealed a.r.base Facts.sealOff (userSide p) := by
  let r : LaunchRecord := {
    vvar := 0xfffff7ffa000, vdso := 0xfffff7ffe000
    fa := CertiFFI.Generic.Deploy.Seccomp.seccompFa
    base := entry - BitVec.ofNat 64 Facts.entryOff
    stackLo := 0xfffffffdf000, stackHi := 0x1000000000000
    rseqArea := 0xaaaaaaaab720, main := 0, tidOf := id }
  let chip : IsaWitness.Std.MemModel.ChipMemConfig :=
    ⟨{mixed := true, lse := true, lse2 := true, lrcpc := true, lrcpc2 := true},
      fun _ => rfl, fun _ => rfl, fun h => h, rfl, rfl⟩
  let a : Setup := ⟨r,"/home/doug/fleet/rw/linuxmap-root/bin/signer-v2.elf".toUTF8.data.toList,
    fun _ => [],IsaWitness.Std.featureAt launch.regs,chip⟩
  obtain ⟨n,ok,c2,events,hl,_,len,miss,guards⟩ := never_exists a
  exact ⟨a,n,ok,c2,events,hl,len,miss,guards⟩

end CertiFFI.Programs.Signer.Runtime.T3
