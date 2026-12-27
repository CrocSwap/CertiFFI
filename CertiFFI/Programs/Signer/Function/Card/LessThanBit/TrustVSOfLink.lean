/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.SealPosFacts
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryRun
public import OSWitness.Deploy.MemLink.Proof

open OSWitness.Deploy.MemLink (sealPos sealPos_spec)
@[expose] public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.OS.MemLink
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std (State)

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat}

/-- The first recorded return selects one suffix. Its start predicate and
the indexed view refer to the very same states and kernel records. -/
theorem trustVS_of_link {C : ChipMemConfig} {P : CycleProj} {r : VA}
    {Start : RealRun → State → O.K → List _root_.OSWitness.Machine.RunStep → List O.K → Prop}
    (hC : C2At O D C P) (hI : HwISAC O real D P) (hR : CovRange O D P)
    (hL : TrustLinkFrom O real D tidOf P main (sealPos P r) Start)
    (single : ExecSingleThread O D main) (x : RealRun) (hx : D.Executes x)
    (n : Nat) (hn : sealPos P r x = some n) :
    ∃ s0 kS seq ks vs, Start x s0 kS seq ks ∧
      SuffixViewAt O real D tidOf main x s0 kS seq ks vs := by
  obtain ⟨⟨c, hc, -⟩, -⟩ := sealPos_spec P r x n hn
  obtain ⟨kS, seq, ks, kf, start, run, suffix, last, out⟩ :=
    trust_of_linkFrom O real D tidOf main C P (sealPos P r) Start hC hI hR hL
      x hx n c hn hc (single x hx)
  obtain ⟨vs, view⟩ := History.suffixView run (fun _ _ h => h) suffix last out
  exact ⟨c.start, kS, seq, ks, vs, start, view⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
