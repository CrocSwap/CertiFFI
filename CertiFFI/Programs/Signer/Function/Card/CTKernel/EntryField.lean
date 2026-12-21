/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.EnvelopeSys
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryAccess
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Entry

/-! Exercise the FE scratch and buffer requirements on the signer entry stack.
These are memory permissions on each entry state. Register values at a particular
BL and the data stored by the caller are established at that call. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Function.CTKernel
set_option autoImplicit false

variable {L : CtKernelLayout} {a : CtSignArgs} {img : CtKernelImage}
  {F : ArmFull.Feature → Bool} {sk sk' msg : Bytes 32} {nd : Option (Bytes 32)}
  {r : LaunchRecord} {k k' : LinuxK} {s t : State} {E : Env}

/-- Use 472 bytes of the shared 4128-byte stack allocation, including
three non-overlapping 32-byte buffers at 8 mod 16. -/
def FieldWorkspace (E : Env) (a : CtSignArgs) (s : State) : Prop :=
  let p := a.sp0 - 4128#64
  let atDepth := FE.CallAccess E s (p + 368#64) (p + 376#64) (p + 408#64) (p + 440#64)
  atDepth 0 ∧ atDepth 16 ∧ atDepth 48 ∧ atDepth 64 ∧ atDepth 80 ∧
    atDepth 144 ∧ atDepth 368 ∧
    FE.Disjoint32 (p + 376#64) (p + 408#64)

/-- A real call may use a smaller frame anywhere in the stack. Indices
count 16-byte stack slots and 8-byte operand slots from the low end.
The actual SP fixes the split. Buffers may alias for in-place operations. -/
def FieldCalls (E : Env) (a : CtSignArgs) (s : State) : Prop :=
  let p := a.sp0 - 4128#64
  ∀ {steps : Nat} {u : State}, SysRun E steps s u →
    ∀ k d r x y : Nat, u.regs.SP_EL0 = p + BitVec.ofNat 64 (16*k) →
      16 ∣ d → d ≤ 16*k →
      16*k ≤ 8*r → 8*r + 32 ≤ 4128 →
      16*k ≤ 8*x → 8*x + 32 ≤ 4128 →
      16*k ≤ 8*y → 8*y + 32 ≤ 4128 →
      FE.CallAccess E u u.regs.SP_EL0 (p + BitVec.ofNat 64 (8*r))
        (p + BitVec.ofNat 64 (8*x)) (p + BitVec.ofNat 64 (8*y)) d

theorem CtSignX.fieldWorkspace (x : CtSignX L a img F sk msg nd r k s)
    (acc : EntryY.AccessOK (ctFullScope L a) k s) (w : E.writes = ctWriteScope a) :
    FieldWorkspace E a s ∧ FieldCalls E a s := by
  have h := x.stack acc w
  obtain ⟨full,disjoint⟩ := FE.workspaceAt h (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,full.access,disjoint⟩,?_⟩
  all_goals try exact (full.limit (by decide) (by decide)).access
  intro steps u run i d dst lhs rhs hsp aligned room dr fr dx fx dy fy
  have b := h.carry run.walk
  rw [hsp]
  apply FE.Workspace.access
  exact ⟨FE.scratchAt b i d aligned room (by omega), FE.operandAt b i dst dr fr,
    FE.operandAt b i lhs dx fx, FE.operandAt b i rhs dy fy⟩

/-- Both states have the same virtual placement. No equality of secret bytes
or equality of the physical pages backing the two states is needed. -/
theorem fieldWorkspacePair (left : CtSignX L a img F sk msg nd r k s)
    (right : CtSignX L a img F sk' msg nd r k' t)
    (ls : EntryY.AccessOK (ctFullScope L a) k s)
    (rt : EntryY.AccessOK (ctFullScope L a) k' t)
    (w : E.writes = ctWriteScope a) :
    (FieldWorkspace E a s ∧ FieldCalls E a s) ∧ (FieldWorkspace E a t ∧ FieldCalls E a t) :=
  ⟨left.fieldWorkspace ls w, right.fieldWorkspace rt w⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
