/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleFirst

open OSWitness.Deploy.MemLink (sealPos)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open OSWitness.Deploy.MemLink
open OSWitness.Deploy.MemLink OSWitness.Machine
set_option autoImplicit false

open OSWitness.Contract OSWitness.Deploy IsaWitness.Std.MemModel
variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {C : ChipMemConfig}
  {x : RealRun} {seq : List RunStep} {ks : List O.K} {k0 : O.K}
  {j n : Nat} {st : RunStep} {c : CycleObs} {r : VA}

/-- Consume the recorded equality for this execution, preserving both memory
images. This applies to all its recorded cycles, including before the cut. -/
theorem recordedSail (c2 : C2At O D C P) (isa : HwISAC O real D P)
    (range : CovRange O D P) (hx : D.Executes x) (h : Recorded P x seq j st) :
    SailCycleV42 real st.pre st.post := by
  obtain ⟨b,obs,pre,post⟩ := h
  rw [pre,post]
  exact sailCycle_of_memmodel O real D C P c2 isa range x hx _ b obs

variable (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
include run

theorem recorded (hj : seq[j]? = some st) (kind : st.kind = .cycle) :
    Recorded P x seq j st := by
  have h := run.2.2.1.1 j st hj
  rw [kind] at h
  exact h.2

/-- The exact additional bound needed to turn an observed hit into a
physical step of the supplied whole run. -/
theorem firstStep (hit : sealPos P r x = some n) (obs : P.obs x n = some c)
    (bound : n < cycleIdx seq seq.length) :
    ∃ i t, seq[i]? = some t ∧ t.kind = .cycle ∧ cycleIdx seq i = n ∧
      t.pre = c.start ∧ t.pre.regs._PC = r ∧
      ∀ j u, j < i → seq[j]? = some u → u.kind = .cycle → u.pre.regs._PC ≠ r :=
  (cut (fun _ _ h k => recorded run h k) hit obs).mp bound

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
