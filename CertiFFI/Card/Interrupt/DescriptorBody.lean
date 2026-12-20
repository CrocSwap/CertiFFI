/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Static

/-! Shape of the program after constructing a GPR access descriptor.
The descriptor argument occurs only in the memory call. Prefix tests
and peeks are restricted to reachable reference registers. Bumps and
skips may change occurrence counters, hence the register-only invariant. -/
@[expose] public section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

inductive DescriptorBody (R : Regs → Prop)
    (allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop)
    (post : Prog → Prop) : (AccessDescriptor → Prog) → Prop where
  | bump {site : Nat} {k : AccessDescriptor → Prog}
      (next : DescriptorBody R @allow post k) :
      DescriptorBody R @allow post (fun a => .bump site (k a))
  | skip {sites : Regs → List Nat} {k : AccessDescriptor → Prog}
      (next : DescriptorBody R @allow post k) :
      DescriptorBody R @allow post (fun a => .skip sites (k a))
  | peek {α : Type} {f : Regs → α} {k : AccessDescriptor → α → Prog}
      (next : ∀ r, R r → DescriptorBody R @allow post (fun a => k a (f r))) :
      DescriptorBody R @allow post (fun a => .peek f (k a))
  | test {cond : State → Bool} {yes no : AccessDescriptor → Prog}
      (left : ∀ s : State, R s.regs → cond s = true → DescriptorBody R @allow post yes)
      (right : ∀ s : State, R s.regs → cond s = false → DescriptorBody R @allow post no) :
      DescriptorBody R @allow post (fun a => .test cond (yes a) (no a))
  | call {α : Type} {m : AccessDescriptor → Mem.Call α} {k : α → Prog}
      (access : allow m) (next : ∀ v, post (k v)) :
      DescriptorBody R @allow post (fun a => .call (fun _ => .mem (m a)) k)

end CertiFFI.Card.Interrupt
end
