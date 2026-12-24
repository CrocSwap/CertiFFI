/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Access
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LiveMapping

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Layout
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Access
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open IsaWitness.Std IsaWitness.Std.Cycle
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000

theorem readGrant {s : State} {P : VA → Prop} {b : VA} {n : Nat}
    (m : Standalone.Mapped P s) (lo : b.toNat + n ≤ 2^55)
    (span : ∀ j < n, P (b + BitVec.ofNat 64 j)) : ReadGrant s b n :=
  ⟨⟨lo, fun j hj => m.normal _ (span j hj)⟩, fun j hj => m.present _ (span j hj)⟩

theorem writeGrant {E : Env} {s : State} {b : VA} {n : Nat} (g : ByteBudget E s b n) :
    WriteGrant E s b n :=
  ⟨⟨g.low, g.normal⟩, g.byte, g.inW⟩

/-- Slot zero is skipped. The addressed range has exactly fifteen rows. -/
def firstRow (l : CtKernelLayout) := l.rodataBase + BitVec.ofNat 64 (l.gTableOff + 72)

theorem rowScope (l : CtKernelLayout) (j : Nat) (hj : j < 15*72) :
    ctRodataScope l (firstRow l + BitVec.ofNat 64 j) := by
  rw [firstRow, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fit := l.gTable_in
  exact ⟨_, by omega, rfl⟩

open Shared.FunctionEntry

/-- Redirection supplies no argument facts. The exercise must establish
its actual SP, GPR and buffer layout at this same state. -/
structure EntryGrants {ret : VA} (e : Shared.FunctionEntry ret) (i : Fin 2) : Prop where
  initial : At env e.pc (e.start i)
  link : (e.start i).regs.gpr[30] = ret
  mapped : Standalone.Mapped scope (e.start i)
  budget : ByteBudget env (e.start i) (Shared.args.sp0 - 4128#64) 4128
  writable : WriteGrant env (e.start i) (Shared.args.sp0 - 4128#64) 4128
  readable : ReadGrant (e.start i) (slot 0) 4096
  table : ReadGrant (e.start i) (firstRow Shared.layout) (15*72)

theorem entryGrants {ret : VA} (e : Shared.FunctionEntry ret) (i : Fin 2) :
    EntryGrants e i := by
  have mem := Standalone.mapped e i
  have budget := e.stack i
  refine ⟨e.initial i, e.link i, mem, budget, writeGrant budget,
    readGrant mem ?_ (covered 0 4096 (by decide)),
    readGrant mem ?_ (fun j hj => .inr (rowScope _ j hj))⟩
  · have low := budget.low
    unfold slot
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    omega
  · have low := (Shared.x i).system.disjoint.low_half _
      (.inr (.inl (rowScope Shared.layout 0 (by decide))))
    simp at low
    omega

end CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Layout
end
