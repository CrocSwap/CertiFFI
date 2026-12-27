/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Stack
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CmovBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.NormLink

/-! Concrete field access and transitive depths for the EC call sites. -/
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false

def fieldDepths : FeStacks where
  cmov := 0
  isZero := 48
  add := 16
  sub := 16
  mul := 64
  sqr := 80
  inv := 368
  norm := 0

structure FieldCall (E : Env) (d : Nat) (s : State) : Prop where
  stack : StackBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 d) d
  resume : ∃ w, E.code (gprAt s 30) w

structure FieldSource (s : State) (d : Nat) (p : BitVec 64) : Prop where
  read : FE.FeReadAccess s p
  sep : DisjointRange p 32 (s.regs.SP_EL0 - BitVec.ofNat 64 d) d

structure FieldTarget (E : Env) (s : State) (d : Nat) (p : BitVec 64) : Prop
    extends FieldSource s d p where
  write : FE.FeWriteAccess E s p

def fieldBinary (E : Env) (d : Nat) (r a b : BitVec 64) (s : State) : Prop :=
  FieldCall E d s ∧ FieldTarget E s d r ∧ FieldSource s d a ∧ FieldSource s d b

def fieldUnary (E : Env) (d : Nat) (r a : BitVec 64) (s : State) : Prop :=
  FieldCall E d s ∧ FieldTarget E s d r ∧ FieldSource s d a

def fieldPres (E : Env) : FePres where
  cmov := CmovAccess E
  isZero := fun a s => FieldCall E 48 s ∧ FieldSource s 48 a
  add := fieldBinary E 16
  sub := fieldBinary E 16
  mul := fieldBinary E 64
  sqr := fieldUnary E 80
  inv := fieldUnary E 368
  norm := NormAccess E

variable {E : Env} {s t : State} {p sp : BitVec 64} {n d depth frame : Nat}

theorem FieldCall.input (h : FieldCall E d s) (src : FieldSource s d p) :
    ∀ j < 32, ¬ InFoot (s.regs.SP_EL0 - BitVec.ofNat 64 d) d (p + BitVec.ofNat 64 j) := by
  intro j hj
  have mem : InRange p 32 (p + BitVec.ofNat 64 j) := ⟨j,hj,rfl⟩
  exact outsideFoot h.stack.low (untagged_of_inRange src.read.low mem) (src.sep _ mem)

theorem FieldCall.output (h : FieldCall E d s) (dst : FieldTarget E s d p) :
    ∀ j < d, ¬ InFoot p 32 (s.regs.SP_EL0 - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
  intro j hj
  have mem : InRange (s.regs.SP_EL0 - BitVec.ofNat 64 d) d
      (s.regs.SP_EL0 - BitVec.ofNat 64 d + BitVec.ofNat 64 j) := ⟨j,hj,rfl⟩
  exact outsideFoot dst.read.low (untagged_of_inRange h.stack.low mem) (fun hq => dst.sep _ hq mem)

theorem StackWindow.target (h : StackWindow E s sp frame depth)
    (own : ByteBudget E s (sp - BitVec.ofNat 64 frame) frame)
    (w : Walks (seeReset s) (seeReset t)) (ht : t.regs.SP_EL0 = sp - BitVec.ofNat 64 frame)
    (hd : d ≤ depth) (k : Nat) (fit : 32*k + 32 ≤ frame) :
    FieldTarget E t d (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 (32*k)) := by
  have perms := fieldSlot own (4*k) (by omega)
  rw [show 8*(4*k) = 32*k by omega] at perms
  refine ⟨⟨perms.1.carry w,?_⟩,perms.2.toFeWriteAccess.carry w⟩
  rw [ht]
  rintro q ⟨j,hj,rfl⟩
  apply h.separate hd
  exact ⟨32*k+j,by omega,by rw [BitVec.add_assoc,BitVec.ofNat_add]⟩

theorem externalSource (read : FE.FeReadAccess s p)
    (sep : DisjointRange p 32 (sp - BitVec.ofNat 64 (frame+depth)) (frame+depth))
    (w : Walks (seeReset s) (seeReset t)) (ht : t.regs.SP_EL0 = sp - BitVec.ofNat 64 frame)
    (hd : d ≤ depth) : FieldSource t d p := by
  refine ⟨read.carry w,?_⟩
  rw [ht]
  exact fun q hq hs => sep q hq (callee_subset_scratch sp frame hd q hs)

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
