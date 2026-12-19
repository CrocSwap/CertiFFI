/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
set_option autoImplicit false

/-- The data of a v1 sequential view (`SeqViewV1`'s body, for one existential). -/
def SeqViewV1Data (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tidOf : Nat → O.Tid) (main : Nat) (x : RealRun) (k0 : O.K) (ys : List State)
    (ks : List O.K) : Prop :=
  OSWitness.Standard.SeqViewV1Data O real D tidOf main x k0 ys ks

/-- An own step whose env chain `k, s ⇝ kp, p` satisfies `P k s kp p` (`OwnStep`'s arms,
verbatim). -/
def OwnStepW (O : OSContract) (P : O.K → State → O.K → State → Prop) (real : Type)
    [SailReal real]
    (D : DeploymentConstraints O) (tid : O.Tid) (k : O.K) (s : State) (k' : O.K) (s' : State) :
    Prop :=
  ∃ kp p, EnvChain O D tid k s kp p ∧ P k s kp p ∧
    ((SailCycleV42 real p s' ∧ p.regs.PSTATE.EL = 0#2 ∧ s'.regs.PSTATE.EL = 0#2 ∧ k' = kp) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.resume s' tid k')) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.block k') ∧ s' = t) ∨
     (p.regs.PSTATE.EL ≠ 0#2 ∧ ∃ r, O.threads.saved kp tid = some r ∧
       ((∃ r', WakeRegs r r' ∧
          O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ kp tid (.resume s' tid k')) ∨
        (s' = p ∧ k' = kp))))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
