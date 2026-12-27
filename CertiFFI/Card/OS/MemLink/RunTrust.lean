/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.SealPos
public import CertiFFI.Card.OS.Standard.V1CallStep
public import OSWitness.Standard.Statements

/-! The run contract for a program with a seal return. Both variants use
the first cycle at that return. A launch pin belongs to the chosen view,
including when there is no return and the view covers the whole run. -/

open OSWitness.Deploy.MemLink (sealPos)
@[expose] public noncomputable section
namespace CertiFFI.Card.OS.MemLink.Run
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- Program data at one load address. The seal marker and the return PC
serve different purposes. The former guards user states and the latter
selects the cut in the recorded cycles. -/
structure Image (O : OSContract) (Layout : Type) where
  sealRet : VA
  marked : UserSide → Prop
  alloc : Layout → UserSide → Prop
  body : (Nat → O.Tid) → Nat → State → List RunStep → List O.K → Prop

/-- Pin the actual launch of this view when its PC matches the entry. -/
def LaunchPin (O : OSContract) (main : Nat) (entryPC : VA) (AtLaunch : O.K → State → Prop)
    (x : RealRun) (k0 : O.K) (ys : List State) (_ks : List O.K) : Prop :=
  ∀ s0, prevState x main ys 0 = some s0 →
    (CertiFFI.Card.OS.Standard.Call.callProj O (.running k0 s0)).pc = entryPC → AtLaunch k0 s0

/-- A launch prefix view of `x` ending at `s0`: `SeqViewV1Data`'s launch, agreement and own-step
clauses on a prefix of `x`'s user states, with the last view state `s0` (the junction with the
suffix). The output clause belongs to the suffix. -/
def PrefixView (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tidOf : Nat → O.Tid) (main : Nat) (x : RealRun) (s0 : State) (k0 : O.K) (ys : List State)
    (ks : List O.K) : Prop :=
  LaunchK O tidOf main x k0 ∧
    ys.map userSide = ((x.states main).map userSide).take ys.length ∧
    ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
    (∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
      ks[i + 1]? = some k' → OwnStep O real D (tidOf main) k s k' s') ∧
    prevState x main ys ys.length = some s0

def StartSeal (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tidOf : Nat → O.Tid) (main : Nat) (marked : UserSide → Prop)
    (SealK : O.K → Prop) (alloc : UserSide → Prop)
    (body : State → List RunStep → List O.K → Prop)
    (x : RealRun) (s0 : State) (kS : O.K) (seq : List RunStep)
    (ks : List O.K) : Prop :=
  SealK kS ∧ alloc (userSide s0) ∧
    (∃ (k0 : O.K) (ys : List State) (ksp : List O.K),
      PrefixView O real D tidOf main x s0 k0 ys ksp ∧
      ksp.getLast? = some kS ∧
      ys.length + (threadStates seq main).length = (x.states main).length ∧
      (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ marked (userSide s))) ∧
    body s0 seq ks

def StartSealL (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tidOf : Nat → O.Tid) (main : Nat) (marked : UserSide → Prop)
    (SealK : O.K → Prop) (alloc : UserSide → Prop)
    (body : State → List RunStep → List O.K → Prop)
    (entryPC : VA) (AtLaunch : O.K → State → Prop)
    (x : RealRun) (s0 : State) (kS : O.K) (seq : List RunStep)
    (ks : List O.K) : Prop :=
  SealK kS ∧ alloc (userSide s0) ∧
    (∃ (k0 : O.K) (ys : List State) (ksp : List O.K),
      PrefixView O real D tidOf main x s0 k0 ys ksp ∧
      ksp.getLast? = some kS ∧
      ys.length + (threadStates seq main).length = (x.states main).length ∧
      (∀ i s, i < ys.length → prevState x main ys i = some s → ¬ marked (userSide s)) ∧
      LaunchPin O main entryPC AtLaunch x k0 ys ksp) ∧
    body s0 seq ks

variable {Layout : Type}

structure RunConditions (O : OSContract) (real : Type) [SailReal real]
    (D : DeploymentConstraints O) (main : Nat) (I : Image O Layout)
    (C : ChipMemConfig) (P : CycleProj) : Prop where
  c2 : C2At O D C P
  isa : HwISAC O real D P
  range : CovRange O D P
  single : ExecSingleThread O D main
  guard : ∀ x, D.Executes x → sealPos P I.sealRet x = none →
    ∀ i s, prevState x main (x.states main) i = some s → ¬ I.marked (userSide s)

structure RunTrust (O : OSContract) (real : Type) [SailReal real]
    (D : DeploymentConstraints O) (tidOf : Nat → O.Tid) (main : Nat)
    (I : Image O Layout) (C : ChipMemConfig) (P : CycleProj)
    (SealK : O.K → Prop) (AL : Layout) : Prop
    extends RunConditions O real D main I C P where
  link : TrustLinkFrom O real D tidOf P main (sealPos P I.sealRet)
    (StartSeal O real D tidOf main I.marked SealK (I.alloc AL) (I.body tidOf main))
  preNone : ∀ x, D.Executes x → sealPos P I.sealRet x = none →
    ∃ k0 ys ks, SeqViewV1Data O real D tidOf main x k0 ys ks

structure RunTrustL (O : OSContract) (real : Type) [SailReal real]
    (D : DeploymentConstraints O) (tidOf : Nat → O.Tid) (main : Nat)
    (I : Image O Layout) (C : ChipMemConfig) (P : CycleProj)
    (SealK : O.K → Prop) (AL : Layout)
    (entryPC : VA) (AtLaunch : O.K → State → Prop) : Prop
    extends RunConditions O real D main I C P where
  link : TrustLinkFrom O real D tidOf P main (sealPos P I.sealRet)
    (StartSealL O real D tidOf main I.marked SealK (I.alloc AL) (I.body tidOf main) entryPC AtLaunch)
  preNone : ∀ x, D.Executes x → sealPos P I.sealRet x = none →
    ∃ k0 ys ks, SeqViewV1Data O real D tidOf main x k0 ys ks ∧
      LaunchPin O main entryPC AtLaunch x k0 ys ks

end CertiFFI.Card.OS.MemLink.Run
