/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Caller
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Allocator
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Objects
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Coverage

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

theorem roots (tables : Nat → Prop) :
    (input tables).roots ≠ [] ∧ ∀ v ∈ (input tables).roots,
      ∃ b ∈ (input tables).live ++ (input tables).staticData, Within b v := by
  change [ctx.addr, scalar.start] ≠ [] ∧
    ∀ v ∈ [ctx.addr, scalar.start], ∃ b ∈ [ctx,scalar.block], Within b v
  refine ⟨List.cons_ne_nil _ _, ?_⟩
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · refine ⟨ctx,List.mem_cons_self,0,?_,?_⟩
    · simp [ctx,chunk_length]
    · simp
  · refine ⟨scalar.block,List.mem_cons_of_mem _ List.mem_cons_self,0,?_,?_⟩
    · rw [scalar_bytes,chunk_length]; decide
    · change scalar.start = scalar.start + BitVec.ofNat 64 0
      simp

/-- Program component of the synthetic seal. The state, kernel, translation
tables and launch record are supplied by the common machine construction. -/
theorem program (tables : Nat → Prop) (r : LaunchRecord) (k : LinuxK) (s : State)
    (place : Placement r) (regs : Registers s) (read : Readback s)
    (sep : ∀ p, tables p → 0x500000000 ≤ p) (desc : ∀ p, Descriptor s p → tables p)
    (resident : ∀ v, mapped v → ¬ k.lazyFree v)
    (alias : ∀ v w mv mw, mapped v → userMap s v = some mv →
      userMap s w = some mw → mv.pa = mw.pa → TagAlias v w) :
    Program (input tables) r k s ∧ Admissible (setup tables) (input tables) r s := by
  have back : Backing (input tables) s := ⟨read, rfl, sep⟩
  constructor
  · refine ⟨readOnly back place.base, text back place.base, relocated back place.base,
      slot read place.base, allocator read place.base regs.tp, tls regs, stack place regs,
      caller place regs tables, ⟨regs.x24, regs.saved⟩, blocks back, frames place tables,
      live place tables, disjoint tables, roots tables, ?_, ?_⟩
    · intro v hv
      have m := covered place hv
      exact ⟨by rw [read.mem m]; rfl, resident _ m⟩
    · intro v w mv mw hv
      exact alias v w mv mw (covered place hv)
  · refine ⟨⟨rfl,rfl,rfl,rfl⟩, ⟨rfl,rfl,incoming read place.base tables⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, buffers read place.base tables, context read place.base,
      ⟨ctx,rfl,?_,rfl,rfl,rfl⟩, objects read tables, ⟨rfl,?_⟩, relative_ok_at r place.base,
      protectedRelro read place.base rfl, ?_, ⟨fun _ => Iff.rfl, desc, ?_⟩⟩
    · simp only [ctx, chunk_length]
    · intro v hv
      obtain rfl := List.mem_singleton.mp (show v ∈ [scalar.start] from hv)
      exact ⟨scalar, List.mem_cons_self, rfl⟩
    · intro v hv m hm
      have mv := covered place hv
      obtain ⟨_,m',h',hp,_⟩ := read v mv
      obtain rfl := Option.some.inj (hm.symm.trans h')
      rw [hp]
      change phys _ = some v ∧ owner _ = some v.toNat
      rw [owner, inverse mv]; exact ⟨rfl,rfl⟩
    · intro p hp
      have lo := sep p hp
      change owner p = none
      rw [owner, phys, ite_eq_right (by omega)]
      rfl

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
