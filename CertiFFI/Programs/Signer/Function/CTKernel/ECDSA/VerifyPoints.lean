/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointLink
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyEffect

/-! Bridge the actual point contracts to the byte view used by the generated verifier blocks. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

open EC CertiFFI.Math.WeierstrassJac FE
open IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.KitMem
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option maxRecDepth 40000

structure Jacobian (s : State) (V : Walk.Bytes) (p : BitVec 64) (a : GejVal) : Prop where
  x : Reads s V p a.x
  y : Reads s V (p + 32#64) a.y
  z : Reads s V (p + 64#64) a.z

structure Affine (s : State) (V : Walk.Bytes) (p : BitVec 64) (a : GeVal) : Prop where
  x : Reads s V p a.x
  y : Reads s V (p + 32#64) a.y
  inf : ReadOK s V (p + 64#64) 8 a.inf

variable {E : Env} {s z : State} {t : StateSnap} {p : BitVec 64} {x : Limbs4}
  {j : GejVal} {a : GeVal}

theorem Reads.actual (r : Reads s t.V p x) (h : atSnap s t z) : FeMemAt z p x := by
  apply feMemAt_of_pair16
  · intro i hi
    rw [el0ReadByte_of_atState h (untagged_of_inRange r.lo.low ⟨i,hi,rfl⟩)]
    exact r.lo.bytes i hi
  · intro i hi
    rw [el0ReadByte_of_atState h (untagged_of_inRange r.hi.low ⟨i,hi,rfl⟩)]
    exact r.hi.bytes i hi

theorem Jacobian.actual (r : Jacobian s t.V p j) (h : atSnap s t z) : GejMemAt z p j :=
  ⟨r.x.actual h,r.y.actual h,r.z.actual h⟩

theorem Affine.actual (r : Affine s t.V p a) (h : atSnap s t z) : GeMemAt z p a := by
  refine ⟨r.x.actual h,r.y.actual h,?_⟩
  intro i hi
  rw [el0ReadByte_of_atState h (untagged_of_inRange r.inf.low ⟨i,hi,rfl⟩)]
  exact r.inf.bytes i hi

theorem localRead {n : Nat} {d : BitVec (n*8)}
    (stack : ByteBudget E s t.sp 496) (i : Nat) (fit : i+n ≤ 496)
    (h : atSnap s t z)
    (bytes : ∀ l < n, el0ReadByte? z (t.sp + BitVec.ofNat 64 i + BitVec.ofNat 64 l) =
      some (d.extractLsb' (8*l) 8)) :
    ReadOK s t.V (t.sp + BitVec.ofNat 64 i) n d := by
  have low : (t.sp + BitVec.ofNat 64 i).toNat + n ≤ 2^55 := by
    have := stack.low
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  refine ⟨?_,?_,low⟩
  · intro l hl
    rw [← el0ReadByte_of_atState h (untagged_of_inRange low ⟨l,hl,rfl⟩)]
    exact bytes l hl
  · intro l hl
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact stack.normal _ (by omega)

theorem fieldRead (stack : ByteBudget E s t.sp 496) (i : Nat) (fit : i+32 ≤ 496)
    (h : atSnap s t z) (mem : FeMemAt z (t.sp + BitVec.ofNat 64 i) x) :
    Reads s t.V (t.sp + BitVec.ofNat 64 i) x := by
  obtain ⟨lo,hi⟩ := pair16_of_feMemAt mem
  refine ⟨localRead stack i (by omega) h lo,?_⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at hi ⊢
  exact localRead stack (i+16) (by omega) h hi

theorem jacobianRead (stack : ByteBudget E s t.sp 496) (i : Nat) (fit : i+96 ≤ 496)
    (h : atSnap s t z) (mem : GejMemAt z (t.sp + BitVec.ofNat 64 i) j) :
    Jacobian s t.V (t.sp + BitVec.ofNat 64 i) j := by
  obtain ⟨rx,ry,rz⟩ := mem
  refine ⟨fieldRead stack i (by omega) h rx,?_,?_⟩
  · rw [BitVec.add_assoc,← BitVec.ofNat_add] at ry ⊢
    exact fieldRead stack (i+32) (by omega) h ry
  · rw [BitVec.add_assoc,← BitVec.ofNat_add] at rz ⊢
    exact fieldRead stack (i+64) (by omega) h rz

theorem affineRead (stack : ByteBudget E s t.sp 496) (i : Nat) (fit : i+72 ≤ 496)
    (h : atSnap s t z) (mem : GeMemAt z (t.sp + BitVec.ofNat 64 i) a) :
    Affine s t.V (t.sp + BitVec.ofNat 64 i) a := by
  obtain ⟨rx,ry,ri⟩ := mem
  refine ⟨fieldRead stack i (by omega) h rx,?_,?_⟩
  · rw [BitVec.add_assoc,← BitVec.ofNat_add] at ry ⊢
    exact fieldRead stack (i+32) (by omega) h ry
  · rw [BitVec.add_assoc,← BitVec.ofNat_add] at ri ⊢
    exact localRead stack (i+64) (by omega) h ri

theorem disjoint (sp : BitVec 64) (i m n : Nat) (fit : i+m ≤ 496) (depth : n ≤ 3312) :
    DisjointRange (sp + BitVec.ofNat 64 i) m (sp - BitVec.ofNat 64 n) n := by
  rintro q ⟨l,hl,rfl⟩ ⟨k,hk,eq⟩
  bv_omega

theorem slots (sp : BitVec 64) (i m k n : Nat) (hi : i+m ≤ 496) (hk : k+n ≤ 496)
    (sep : i+m ≤ k ∨ k+n ≤ i) :
    DisjointRange (sp + BitVec.ofNat 64 i) m (sp + BitVec.ofNat 64 k) n := by
  rintro q ⟨l,hl,rfl⟩ ⟨j,hj,eq⟩
  bv_omega

def Protected (sp : BitVec 64) (k n depth : Nat) (q : BitVec 64) :=
  Untagged q ∧ ¬ InRange (sp + BitVec.ofNat 64 k) n q ∧ ¬ InStackScratch sp depth q

theorem resumeView {u : State} {l : Nat} {k n depth : Nat}
    (fit : k+n ≤ 496) (bound : depth ≤ 3312)
    (h : atSnap s t z) (run : Run E l z u)
    (saved : CalleeSavedEq z u) (mem : MemAgreeOn (Protected t.sp k n depth) z u) :
    ∃ w, atSnap s w u ∧ Effect t k n w := by
  classical
  let V : Walk.Bytes := fun q => if Untagged q then el0ReadByte? u q else t.V q
  have stable (q) (away : ¬ InRange (t.sp + BitVec.ofNat 64 k) n q)
      (safe : ¬ InStackScratch t.sp depth q) : V q = t.V q := by
    unfold V
    split
    · rename_i low
      exact (mem q ⟨low,away,safe⟩).trans (el0ReadByte_of_atState h low)
    · rfl
  refine ⟨⟨u.regs.gpr,t.sp,none,V⟩,⟨h.1.trans run.walk,rfl,saved.2.trans h.2.2.1,trivial,?_⟩,
    ⟨⟨rfl,?_⟩,?_,?_⟩⟩
  · intro q l
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
    exact (ite_eq_left l).symm
  · intro i lo hi
    have eq := saved.1 i.val lo (by omega)
    rw [gprAt_eq_getElem i.isLt,gprAt_of_atState h i.isLt] at eq
    exact eq
  · intro i m hi sep j hj
    exact stable _ (slots _ _ _ _ _ hi fit sep _ ⟨j,hj,rfl⟩)
      (disjoint _ _ _ _ hi bound _ ⟨j,hj,rfl⟩)
  · intro q b
    apply stable
    · have far := outside b k n fit
      rw [show t.sp + 496#64 - 496#64 = t.sp by bv_omega] at far
      rintro ⟨i,hi,rfl⟩
      bv_omega
    · have far := nestedOutside b depth bound
      rintro ⟨i,hi,rfl⟩
      bv_omega

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
