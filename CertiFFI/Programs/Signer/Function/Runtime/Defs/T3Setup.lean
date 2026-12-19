/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Never
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.IsCanonicalClaim
public import CertiFFI.Deploy.Seccomp

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

open IsaWitness.Std.MemModel

/-- Shared by both arms, including the OS interpretation of seccomp. -/
structure Setup where
  r : LaunchRecord
  path : List UInt8
  fp : State → List Buffer
  features : ArmFull.Feature → Bool
  chip : ChipMemConfig

abbrev Setup.deploy (a : Setup) (E : RealRun → Prop) :=
  signerD a.r a.path a.fp a.features E

def Setup.image (a : Setup) : CardImage := signerImage a.r ltbImg

/-- Single-execution trace checks can be proved independently before joining runs. -/
def TraceOK (a : Setup) (x : RealRun) (P : CycleProj) : Prop :=
  (HwISAC a.r.os Rat (a.deploy (· = x)) P) ∧
  (CovRange a.r.os (a.deploy (· = x)) P)

structure Never where
  launch : State
  post : List State
  out : List (BitVec 8) × List (BitVec 8)
  obs : List CycleObs
  k : LinuxK
  ks : List LinuxK

def Never.run (n : Never) (a : Setup) := runN a.r.main n.launch n.post n.out

def Never.proj (n : Never) (a : Setup) : CycleProj :=
  insertN ⟨fun _ _ => none⟩ (n.run a) n.obs

/-- Positive antecedent, same launch view and a nonempty recorded run. -/
def Never.OK (n : Never) (a : Setup) : Prop :=
  (a.r.fa = CertiFFI.Deploy.Seccomp.seccompFa) ∧
  (TraceOK a (n.run a) (n.proj a)) ∧
  (Miss a.r n.launch n.post n.obs) ∧
  (Launch a.r a.path a.fp (n.run a) n.k n.post n.launch) ∧
  (CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data a.r.os Rat (a.deploy (· = n.run a)) a.r.tidOf a.r.main
    (n.run a) n.k n.post n.ks)

end CertiFFI.Programs.Signer.Runtime.T3
