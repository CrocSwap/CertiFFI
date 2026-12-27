/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.EntryAccess
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Link

/-! Field-call memory obligations at a shared entry. The stack is partitioned
into scratch space below the incoming SP and caller-owned buffers above it.
Register arguments and contents are specific to the invocation. -/
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Math.Limbs4
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

structure Workspace (E : Env) (s : State) (sp r x y : BitVec 64) (depth : Nat) : Prop where
  scratch : Scratch E s sp depth
  dst : Operand E s sp r
  lhs : Operand E s sp x
  rhs : Operand E s sp y

variable {E : Env} {s : State} {base sp r x y : BitVec 64} {n : Nat} {a b : Limbs4}

/-- Tagged non-interference in the directions used by the linked contracts.
The destination can also be read, as required by from_bytes. -/
structure CallAccess (E : Env) (s : State) (sp r x y : BitVec 64) (d : Nat) : Prop
    extends Workspace E s sp r x y d where
  inputX : ∀ j < 32, ¬ InFoot (sp - BitVec.ofNat 64 d) d (x + BitVec.ofNat 64 j)
  inputY : ∀ j < 32, ¬ InFoot (sp - BitVec.ofNat 64 d) d (y + BitVec.ofNat 64 j)
  inputR : ∀ j < 32, ¬ InFoot (sp - BitVec.ofNat 64 d) d (r + BitVec.ofNat 64 j)
  output : ∀ j < d, ¬ InFoot r 32 (sp - BitVec.ofNat 64 d + BitVec.ofNat 64 j)

theorem Workspace.access {d : Nat} (w : Workspace E s sp r x y d) :
    CallAccess E s sp r x y d :=
  ⟨w,w.scratch.input w.lhs (Nat.le_refl d),w.scratch.input w.rhs (Nat.le_refl d),
    w.scratch.input w.dst (Nat.le_refl d),w.scratch.output w.dst (Nat.le_refl d)⟩

/-- A 368-byte scratch region followed by three caller buffers, with an
eight-byte gap to exercise the non-pair-aligned case. The construction is
about placement inside a stack, independent of what its bytes contain. -/
theorem workspaceAt (h : ByteBudget E s base n) (fits : 472 ≤ n) :
    Workspace E s (base + 368#64) (base + 376#64) (base + 408#64) (base + 440#64) 368 ∧
      Disjoint32 (base + 376#64) (base + 408#64) := by
  refine ⟨⟨scratchAt h 23 368 (by decide) (by decide) (by omega), operandAt h 23 47 (by decide) (by omega),
    operandAt h 23 51 (by decide) (by omega), operandAt h 23 55 (by decide) (by omega)⟩, ?_⟩
  have := h.low
  left
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

namespace Workspace
theorem limit {d : Nat} (w : Workspace E s sp r x y 368)
    (size : d ≤ 368) (aligned : 16 ∣ d) : Workspace E s sp r x y d :=
  ⟨⟨Nat.le_trans size w.scratch.room,w.scratch.frame d size aligned⟩,w.dst,w.lhs,w.rhs⟩

theorem norm (w : Workspace E s sp r x y 0)
    (h0 : s.regs.gpr[0] = r) (mem : FeMemAt s r a) :
    NormBase E r s s ∧ FeMemAt s r a :=
  ⟨⟨h0,rfl,fun _ _ _ => rfl,w.dst.read,w.dst.write.toFeWriteAccess,fun _ _ _ => rfl⟩,mem⟩

theorem cmov (w : Workspace E s sp r x y 0)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x)
    (flag : BitVec 64) (h2 : s.regs.gpr[2] = flag) (mr : FeMemAt s r a) (mx : FeMemAt s x b) :
    CmovBase E r x s s ∧ s.regs.gpr[2] = flag ∧ FeMemAt s r a ∧ FeMemAt s x b :=
  ⟨⟨h0,h1,rfl,fun _ _ _ => rfl,w.dst.read,w.lhs.read,w.dst.write,fun _ _ _ => rfl⟩,h2,mr,mx⟩

variable (hsp : s.regs.SP_EL0 = sp)
include hsp

theorem add (w : Workspace E s sp r x y 16)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x) (h2 : s.regs.gpr[2] = y)
    (mx : FeMemAt s x a) (my : FeMemAt s y b) :
    AddEntry E r x y (sp - 16#64) a b s s :=
  ⟨rfl,h0,h1,h2,by rw [hsp,BitVec.sub_add_cancel],
    w.scratch.stack.toStackBudget,
    w.lhs.read,w.rhs.read,w.dst.read,w.dst.write.toFeWriteAccess,mx,my,
    w.scratch.input w.lhs (by decide),w.scratch.input w.rhs (by decide),
    w.scratch.output w.dst (by decide)⟩

theorem sub (w : Workspace E s sp r x y 16)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x) (h2 : s.regs.gpr[2] = y)
    (mx : FeMemAt s x a) (my : FeMemAt s y b) (ca : FeCanonical a) (cb : FeCanonical b) :
    SubEntry E r x y (sp - 16#64) a b s s :=
  ⟨rfl,h0,h1,h2,by rw [hsp,BitVec.sub_add_cancel],mx,my,ca,cb,
    w.lhs.read,w.rhs.read,w.dst.read,w.dst.write.toFeWriteAccess,
    w.scratch.stack.toStackBudget,
    w.scratch.input w.lhs (by decide),w.scratch.input w.rhs (by decide),
    w.scratch.output w.dst (by decide)⟩

theorem mul (w : Workspace E s sp r x y 64)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x) (h2 : s.regs.gpr[2] = y)
    (mx : FeMemAt s x a) (my : FeMemAt s y b) :
    MulEntry E r x y (sp - 64#64) a b s s :=
  ⟨rfl,h0,h1,h2,by rw [hsp,BitVec.sub_add_cancel],
    w.scratch.stack.toStackBudget,
    w.lhs.read,w.rhs.read,w.dst.read,w.dst.write.toFeWriteAccess,mx,my,
    w.scratch.input w.lhs (by decide),w.scratch.input w.rhs (by decide),
    w.scratch.output w.dst (by decide)⟩

theorem isZero (w : Workspace E s sp r x y 48)
    (h0 : s.regs.gpr[0] = x) (mx : FeMemAt s x a) :
    IsZeroState E x (sp - 48#64) a s s 0 :=
  ⟨h0,by rw [hsp,BitVec.sub_add_cancel],fun _ _ _ => rfl,w.lhs.read,
    w.scratch.stack.toStackBudget,mx,fun _ _ => rfl⟩

theorem fromBytes (w : Workspace E s sp r x y 16)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x)
    {bytes : Nat → BitVec 8} (mx : Bytes32MemAt s x bytes) :
    FromBytesState E r x (sp - 16#64) bytes s s 0 :=
  ⟨h0,h1,by rw [hsp,BitVec.sub_add_cancel],fun _ _ _ => rfl,
    w.scratch.stack.toStackBudget,
    w.lhs.read,w.dst.read,w.dst.write,mx,fun _ _ => rfl⟩

theorem toBytes (w : Workspace E s sp r x y 64)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x) (mx : FeMemAt s x a) :
    ToBytesState E r x (sp - 64#64) a s s 0 := by
  have f := w.scratch.stack
  exact ⟨h0,h1,by rw [hsp,BitVec.sub_add_cancel],fun _ _ _ => rfl,
    ⟨f.toStackBudget,(f.write 48 8 (by decide)).1.1⟩,w.lhs.read,
    ⟨w.dst.read,w.dst.write.toFeWriteAccess⟩,mx,fun _ _ => rfl⟩

theorem sqr (w : Workspace E s sp r x y 80)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x) (mx : FeMemAt s x a) :
    SqrState E r x (sp - 16#64) a s s 0 := by
  have f := w.scratch.stack.toStackBudget
  exact ⟨h0,h1,by rw [hsp,BitVec.sub_add_cancel],fun _ _ _ => rfl,
    by rw [show sp - 16#64 - 64#64 = sp - 80#64 by bv_omega]; exact f,
    w.lhs.read,w.dst.read,w.dst.write.toFeWriteAccess,mx,fun _ _ => rfl⟩

theorem neg (w : Workspace E s sp r x y 64)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x) (mx : FeMemAt s x a) :
    NegState E r x (sp - 48#64) a s s 0 := by
  have f := w.scratch.stack.toStackBudget
  exact ⟨h0,h1,by rw [hsp,BitVec.sub_add_cancel],fun _ _ _ => rfl,
    by rw [show sp - 48#64 - 16#64 = sp - 64#64 by bv_omega]; exact f,
    w.lhs.read,w.dst.read,w.dst.write.toFeWriteAccess,mx,fun _ _ => rfl⟩

theorem sqrN (w : Workspace E s sp r x y 144)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x)
    (h2 : s.regs.gpr[2].extractLsb' 0 32 = BitVec.ofNat 32 n) (mx : FeMemAt s x a) :
    SqrNFrontState E r x (sp - 64#64) a n s s 0 := by
  have f := w.scratch.stack.toStackBudget
  exact ⟨h0,h1,h2,by rw [hsp,BitVec.sub_add_cancel],fun _ _ _ => rfl,
    by rw [show sp - 64#64 - 80#64 = sp - 144#64 by bv_omega]; exact f,
    w.lhs.read,⟨w.dst.read,w.dst.write.toFeWriteAccess⟩,mx,fun _ _ => rfl⟩

theorem inv (w : Workspace E s sp r x y 368)
    (h0 : s.regs.gpr[0] = r) (h1 : s.regs.gpr[1] = x) (mx : FeMemAt s x a) :
    InvPre E r x (sp - 224#64) a s s := by
  have f := w.scratch.stack.toStackBudget
  exact ⟨h0,h1,by rw [hsp,BitVec.sub_add_cancel],fun _ _ _ => rfl,
    ⟨by rw [show sp - 224#64 - 144#64 = sp - 368#64 by bv_omega]; exact f,
      w.lhs.read,w.dst.read,w.dst.write.toFeWriteAccess⟩,mx,fun _ _ => rfl⟩

end Workspace
end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
