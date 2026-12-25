/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Witness

/-! The entry conditions of the comparison and of its constant-time claim can hold for a process
that has installed no system-call filter and has not set `no_new_privs`. The machine and the
process are those of `Witness` and `EntryCT0Witness`; only these two settings differ. This does
not say that the signing program's own call meets the conditions. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Chip
set_option autoImplicit false

/-- The same process without a system-call filter and without `no_new_privs`. -/
@[expose] def withoutFilter (k : LinuxK) : LinuxK :=
  { k with seccompFilters := [], noNewPrivs := false }

variable {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}

theorem Environment.withoutFilter {P : VA → Prop} (x : Environment r P k s) :
    Environment r P (withoutFilter k) s :=
  ⟨x.level, x.pending, x.threads, x.signals, x.filter, x.mode,
    ⟨x.quiet.handled, x.quiet.single, x.quiet.rseq, x.quiet.low, x.quiet.lazy⟩,
    x.isolated, x.registered, x.flags, x.tagged⟩

theorem XL.withoutFilter (x : XL r e k s) : XL r e (withoutFilter k) s :=
  ⟨x.env.withoutFilter, x.footprint, x.left, x.right, x.link, x.stack, x.entry, x.system,
    x.resident⟩

theorem InitialAccess.withoutFilter (x : InitialAccess r k s) :
    InitialAccess r (EntryCard.withoutFilter k) s :=
  ⟨x.read, x.fetch, x.write, x.ram, x.aliases, x.tags, x.tables⟩

/-- The comparison's entry conditions hold together without a filter. -/
theorem entryWithoutFilter : ∃ r e k s, k.seccompFilters = [] ∧ k.noNewPrivs = false ∧
    XL r e k s ∧ (∃ i : Fin 20, CoreMatches (GB10.core i) s.regs) ∧ InitialAccess r k s := by
  obtain ⟨r, e, k, s, x, core, access⟩ := entryAccessWitness
  exact ⟨r, e, EntryCard.withoutFilter k, s, rfl, rfl, x.withoutFilter, core,
    InitialAccess.withoutFilter access⟩

/-- Two entries with different secrets, both without a filter. -/
theorem CT0.pairWithoutFilter : ∃ r k₁ k₂ s₁ s₂ e₁ e₂,
    (k₁.seccompFilters = [] ∧ k₁.noNewPrivs = false) ∧
    (k₂.seccompFilters = [] ∧ k₂.noNewPrivs = false) ∧
    CT0.CT0X r k₁ k₂ s₁ s₂ e₁ e₂ ∧ e₁.a ≠ e₂.a := by
  obtain ⟨r, k₁, k₂, s₁, s₂, e₁, e₂, x, ne⟩ := CT0.ct0Witness
  exact ⟨r, EntryCard.withoutFilter k₁, EntryCard.withoutFilter k₂, s₁, s₂, e₁, e₂,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨⟨x.left.1.withoutFilter, x.left.2⟩, ⟨x.right.1.withoutFilter, x.right.2⟩,
      ⟨InitialAccess.withoutFilter x.access.1, InitialAccess.withoutFilter x.access.2⟩,
      x.pa, x.pb, x.ret, x.policy, x.low, x.content, x.pstate⟩, ne⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
