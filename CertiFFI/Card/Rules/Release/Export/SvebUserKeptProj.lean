/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrame

@[expose] public section
/-! [X] Projections of `UserKept` (l6-prove request, 2026-12-16).

`UserKept A B` unfolds to a conjunction whose `Z`-register conjunct carries an auxiliary index
proof. A client that destructures a `UserKept` hypothesis (`obtain ⟨..⟩ := h`, `h.2.1`) puts that
unfolded conjunction, aux constant included, into its own proof term. These lemmas are stated on
`UserKept` itself, so a client that uses them never unfolds it and the aux constant stays here.

* `userKept_sp`, `userKept_el`, `userKept_n`, `userKept_z`, `userKept_c`, `userKept_v`,
  `userKept_vlow`: one per conjunct.
* `userKept_intro`: build `UserKept` from the same facts. -/
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model

theorem userKept_sp {A B : Regs} (h : UserKept A B) : B.SP_EL0 = A.SP_EL0 := h.1

theorem userKept_el {A B : Regs} (h : UserKept A B) : B.PSTATE.EL = A.PSTATE.EL := h.2.1

theorem userKept_n {A B : Regs} (h : UserKept A B) : B.PSTATE.N = A.PSTATE.N := h.2.2.1

theorem userKept_z {A B : Regs} (h : UserKept A B) : B.PSTATE.Z = A.PSTATE.Z := h.2.2.2.1

theorem userKept_c {A B : Regs} (h : UserKept A B) : B.PSTATE.C = A.PSTATE.C := h.2.2.2.2.1

theorem userKept_v {A B : Regs} (h : UserKept A B) : B.PSTATE.V = A.PSTATE.V := h.2.2.2.2.2.1

theorem userKept_vlow {A B : Regs} (h : UserKept A B) (i : Fin 32) :
    (B._Z[i]).extractLsb' 0 128 = (A._Z[i]).extractLsb' 0 128 := h.2.2.2.2.2.2 i

theorem userKept_intro {A B : Regs} (hsp : B.SP_EL0 = A.SP_EL0) (hel : B.PSTATE.EL = A.PSTATE.EL)
    (hn : B.PSTATE.N = A.PSTATE.N) (hz : B.PSTATE.Z = A.PSTATE.Z) (hc : B.PSTATE.C = A.PSTATE.C)
    (hv : B.PSTATE.V = A.PSTATE.V)
    (hvl : ∀ i : Fin 32, (B._Z[i]).extractLsb' 0 128 = (A._Z[i]).extractLsb' 0 128) :
    UserKept A B :=
  ⟨hsp, hel, hn, hz, hc, hv, hvl⟩

end CertiFFI.Card.Rules.Release.Export.SvebM1b
