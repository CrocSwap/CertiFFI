/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluXLabels
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpRead

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
set_option autoImplicit false

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The per-state facts an `LDP` word's paired read needs, at the word's own start state
(`CT0LdpCard.LdpReadFacts`). -/
abbrev LdpX (x : Impl.Forms.LoadStore.LdpOffset.Fields) (s : State) : Prop :=
  CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.LdpReadFacts (fun p => ¬ sec p) x s

/-- The `I` part of an `LDP` word's start label. -/
def ltbIL (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields) (s : State) : Prop :=
  ltbIX base pa pb sec r0 k s ∧ LdpX sec x s

/-- An `LDP` word's step start label. -/
noncomputable def ltbSL (k : Nat) (x : Impl.Forms.LoadStore.LdpOffset.Fields) : SLab where
  lab := (ltbS base pa pb sec r0 k).lab
  sinv := fun s => ltbIL base pa pb sec r0 k x s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)

/-- **O9b, `LDP` word `k`** at `ltbSL k x`. -/
def O9bWordL (real : Type) [SailReal real] (k : Nat)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields) : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbSL base pa pb sec r0 k x)
    (ltbSL base pa pb sec r0 k x) (ltbESN base pa pb sec r0 k) Eq
    (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words k))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
