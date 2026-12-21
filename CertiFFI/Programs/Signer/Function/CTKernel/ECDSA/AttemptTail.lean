/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptExit
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Connect the mask stores, both serializations and the epilogue. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaAttemptBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

variable {E : Env} {s : State} {v t u : StateSnap} {sp : BitVec 64} {base : BitVec 64}

open V (Reads Written writeResult Octets part source)
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
variable {sc : BitVec 64}

open EC FE CertiFFI.Math.WeierstrassJac
open V (Curve TableView Effect Affine encoded transfer)

variable {d k m : Octets} {i n : Nat} {a : GeVal}

open V (put putHere putOther Same)
open Scalar.CtScToBytes (patchBytes32)

def slots (w : Walk.Bytes) (sp p : BitVec 64) (b : BitVec 8) (r x : Limbs4) :=
  put (put (writeByte w p b) (sp + 264#64) r) (sp + 232#64) x

theorem slotsRead (stack : ByteBudget E s sp 496) (w : Walk.Bytes) (p : BitVec 64)
    (b : BitVec 8) (r x : Limbs4) :
    Reads s (slots w sp p b r x) (sp + 264#64) r ∧
    Reads s (slots w sp p b r x) (sp + 232#64) x := by
  refine ⟨(putHere stack 264 (by decide) (writeByte w p b) r).move ?_,
    putHere stack 232 (by decide) _ x⟩
  exact putOther _ sp x 232 264 32 (by decide) (by decide) (by decide)

theorem afterOutput (h : Frame s v t)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (b : BitVec 8) (r x : Limbs4) :
    Saves s (serialized (slots t.V t.sp v.g[0] b r x) v.g[0] r x) t.sp v.g := by
  let w := writeByte t.V v.g[0] b
  let a := put w (t.sp + 264#64) r
  let c := slots t.V t.sp v.g[0] b r x
  let z := patchBytes32 c (v.g[0] + 1#64) (scToBytes r)
  have same (i : Nat) (lo : 400 ≤ i) (fit : i+16 ≤ 496) :
      Same t.V (serialized c v.g[0] r x) (t.sp + BitVec.ofNat 64 i) 16 := by
    have e : Same t.V w (t.sp + BitVec.ofNat 64 i) 16 := by
      simpa only [w,writeByte,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
        outsideWrite (w := t.V) (f := fun _ => b) (off := 0) (len := 1) sep h.sp fit (by decide)
    have f := putOther w t.sp r 264 i 16 (by decide) fit (by omega)
    have g := putOther a t.sp x 232 i 16 (by decide) fit (by omega)
    have j1 : Same c z (t.sp + BitVec.ofNat 64 i) 16 :=
      outsideWrite (off := 1) (len := 32) sep h.sp fit (by decide)
    have j2 : Same z (serialized c v.g[0] r x) (t.sp + BitVec.ofNat 64 i) 16 :=
      outsideWrite (w := z) (f := fun i => (scToBytes x)[i]?.getD 0) (off := 33) (len := 32) sep h.sp fit (by decide)
    intro j hj
    exact (j2 j hj).trans ((j1 j hj).trans ((g j hj).trans ((f j hj).trans (e j hj))))
  exact ⟨transfer h.saves.at400 (same 400 (by decide) (by decide)),
    transfer h.saves.at416 (same 416 (by decide) (by decide)),
    transfer h.saves.at432 (same 432 (by decide) (by decide)),
    transfer h.saves.at448 (same 448 (by decide) (by decide)),
    transfer h.saves.at464 (same 464 (by decide) (by decide)),
    transfer h.saves.at480 (same 480 (by decide) (by decide))⟩

def recovery (t : StateSnap) (y : BitVec 32) : BitVec 8 :=
  (((0#64 - status t).setWidth 2) &&&
    ((t.g[20].setWidth 1 +++ y.setWidth 1) ^^^ t.g[21].setWidth 2)).setWidth 8

def outputMem (v t : StateSnap) (y : BitVec 32) (r x : Limbs4) :=
  let rr := maskScalar r (0#64 - status t)
  let xx := maskScalar x (0#64 - status t)
  writeByte (serialized (slots t.V t.sp v.g[0] ((status t).setWidth 8) rr xx)
    v.g[0] rr xx) (v.g[0] + 65#64) (recovery t y)

private theorem tailJoin (im : Code E base) (ar : OutputSites E base sc)
    (acc : AttemptAccess E s v) (h : Frame s v t)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (y : BitVec 32) (r x : Limbs4)
    (b : StateSnap) (run : Contract E (pcAt base 76) (pcAt base 105) (atSnap s t) (atSnap s b))
    (sp : b.sp = t.sp) (p : b.g[0] = t.g[19] + 1#64) (q : b.g[1] = t.sp + 264#64)
    (o : b.g[19] = t.g[19]) (f : b.g[29] = t.g[29]) (mask : b.g[22] = 0#64 - status t)
    (recov : b.g[20].setWidth 2 = (t.g[20].setWidth 1 +++ y.setWidth 1) ^^^ t.g[21].setWidth 2)
    (mem : b.V = slots t.V t.sp v.g[0] ((status t).setWidth 8)
      (maskScalar r (0#64 - status t)) (maskScalar x (0#64 - status t))) :
    ∃ u, Contract E (pcAt base 76) (pcAt base 119) (atSnap s t) (atSnap s u) ∧
      u.g[30] = v.g[30] ∧ Restored v u ∧ u.V = outputMem v t y r x := by
  have stack := h.toLive.stack acc
  let mr := maskScalar r (0#64 - status t)
  let mx := maskScalar x (0#64 - status t)
  obtain ⟨r1,r2⟩ := slotsRead stack t.V v.g[0] ((status t).setWidth 8) mr mx
  rw [← mem] at r1 r2
  rw [h.out] at p o
  rw [← q] at r1
  rw [← sp] at r2
  obtain ⟨z,rz,ez,mz⟩ := serializeBoth im ar acc.dstByte sep (t := b) (sp.trans h.sp)
    (by rw [sp]; exact f.trans h.fp) o p r1 r2
  have sz := ez.sp.trans sp
  have oz : z.g[19] = v.g[0] := (ez.regs 19 (by decide) (by decide)).trans o
  have sv : Saves s z.V z.sp v.g := by
    rw [mz,mem,sz]
    exact afterOutput h sep _ _ _
  have ok : stackOK z.sp 31#5 := by
    rw [sz]; intro _; simpa using stack.alignBits 0 (by decide)
  have fin := exitRun im sv (sz.trans h.sp) oz ok sep (acc.dstByte 65 (by decide))
  refine ⟨exitSnap base v z,(run.seq rz).seq fin,exitRegs base v z 30 (by decide),
    ⟨exitSP (sz.trans h.sp),fun i lo _ => exitRegs base v z i lo⟩,?_⟩
  have flag : z.g[22] = 0#64 - status t :=
    (ez.regs 22 (by decide) (by decide)).trans mask
  have bits : z.g[20] = b.g[20] := ez.regs 20 (by decide) (by decide)
  rw [exitMem,oz,mz,mem,flag,bits]
  rw [recov]
  rfl

private theorem maskSP (t : StateSnap) (base : BitVec 64) (y : BitVec 32) (r x : Limbs4) :
    (masked base t y r x).sp = t.sp := by simp only [masked, block18_out]

private theorem maskSlots (t : StateSnap) (base : BitVec 64) (y : BitVec 32) (r x : Limbs4)
    (fp : t.g[29] = t.sp + 400#64) (o : BitVec 64) (he : t.g[19] = o) :
    (masked base t y r x).V = slots t.V t.sp o ((status t).setWidth 8)
      (maskScalar r (0#64 - status t)) (maskScalar x (0#64 - status t)) := by
  subst o
  exact maskMem base t y r x fp

theorem tailRun (im : Code E base) (ar : OutputSites E base sc)
    (acc : AttemptAccess E s v) (h : Frame s v t)
    (sep : ∀ j, j < 66 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j))
    (y : BitVec 32) (r x : Limbs4)
    (rd : ReadOK s t.V (t.sp + 64#64) 4 y)
    (rr : Reads s t.V (t.sp + 264#64) r) (rx : Reads s t.V (t.sp + 232#64) x) :
    ∃ u, Contract E (pcAt base 76) (pcAt base 119) (atSnap s t) (atSnap s u) ∧
      u.g[30] = v.g[30] ∧ Restored v u ∧ u.V = outputMem v t y r x := by
  have stack := h.toLive.stack acc
  have wr := acc.dstByte 0 (by decide)
  simp only [BitVec.add_zero] at wr
  have run := maskRun base t y r x im h stack sep wr rd rr rx
  have ptr := maskPointer base t y r x h.fp
  exact tailJoin im ar acc h sep y r x (masked base t y r x) run (maskSP t base y r x)
    ptr.1 ptr.2.1 ptr.2.2.1 ptr.2.2.2 (maskValue base t y r x) (recoveryBits base t y r x)
    (maskSlots t base y r x h.fp _ h.out)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
