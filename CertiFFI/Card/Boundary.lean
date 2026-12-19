/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace CertiFFI.Card.Boundary

/-- Obligations on a cycle boundary, with separate register and memory projections. -/
def valid {S R M : Type} (regs : S → R) (mem : S → M) (ready : S → Prop)
    (next current quiet : R → Prop) (code layout : M → Prop) (s : S) : Prop :=
  ready s ∧ next (regs s) ∧ current (regs s) ∧ quiet (regs s) ∧ code (mem s) ∧ layout (mem s)

/-- Restrict a machine to states satisfying a boundary predicate. -/
abbrev St {S : Type} (inv : S → Prop) := {s : S // inv s}

/-- Both endpoints satisfy the invariant by construction. -/
def step {S : Type} {inv : S → Prop} (rel : S → S → Prop) (a b : St inv) : Prop :=
  rel a.val b.val

/-- Read a view through the subtype without a second state representation. -/
def project {S V : Type} {inv : S → Prop} (view : S → V) (a : St inv) : V := view a.val

end CertiFFI.Card.Boundary
