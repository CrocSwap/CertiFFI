/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std
open IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false

def Safe (p : Prog) : Prop := ∀ G : Regs → Prop, p.CallArgs @LandScopeQ357S G

def Scoped {f : Form} (d : FormData f) : Prop :=
  ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields),
    WordOK357S (d.encode x) → (cs.prog real x).CallArgs @LandScopeQ357S (fun _ => True)

end CertiFFI.Card.Execution.Memory.Translation.Scope357
