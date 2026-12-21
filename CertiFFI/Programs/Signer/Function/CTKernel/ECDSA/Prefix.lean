/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Key

public import CertiFFI.Math.Limbs4
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! Entry and continuations of the scalar calls in sign_inner. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

open CertiFFI.Math.Limbs4

structure Kept (c : Call) (t : StateSnap) : Prop extends Stable c t where
  flag : low t.g[22] = low c.init.g[4]
  data : t.g[23] = c.init.g[3]

structure DecodeArgs (c : Call) (t : StateSnap) : Prop extends Kept c t where
  out : t.g[0] = c.sp + 104#64
  src : t.g[1] = c.init.g[1]

def InRange (c : Call) : Prop :=
  0 < Drbg.decode c.a.sk ∧
    Drbg.decode c.a.sk < CertiFFI.Programs.Signer.Spec.Secp256k1.Words.scalarModulus.toNat

structure Value (c : Call) (t : StateSnap) (x : Limbs4) (ov : Bool) : Prop extends Kept c t where
  bytes : SHA.Init.ScalarAt t.V (c.sp + 104#64) x.val
  valid : ov = false → x.val ≠ 0 → c.es.secretValid c.a.sk = true
  accepts : InRange c → ov = false ∧ x.val ≠ 0

structure Decoded (c : Call) (t : StateSnap) : Prop where
  result : ∃ x ov, Value c t x ov ∧ t.g[0] = bit ov

structure CheckArgs (c : Call) (x : Limbs4) (ov : Bool) (t : StateSnap) : Prop extends Value c t x ov where
  one : t.g[24] = 1#64
  ok : t.g[25] = bit (!ov)
  ptr : t.g[0] = c.sp + 104#64

structure Tested (c : Call) (t : StateSnap) : Prop extends Kept c t where
  result : ∃ ov zero, t.g[0] = bit zero ∧ t.g[24] = 1#64 ∧ t.g[25] = bit (!ov) ∧
    ((ov || zero) = false → c.es.secretValid c.a.sk = true) ∧
    (InRange c → (ov || zero) = false)

structure Accepted (c : Call) (t : StateSnap) : Prop extends Kept c t where
  valid : c.es.secretValid c.a.sk = true

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem Kept.pass (k : Kept c t) (sp : u.sp = t.sp) (mem : u.V = t.V)
    (regs : ∀ i : Fin 31, 19 ≤ i.val → i.val ≠ 24 → i.val ≠ 25 → u.g[i.val] = t.g[i.val]) :
    Kept c u := by
  have r (i : Fin 31) (lo : 19 ≤ i.val) (hi : i.val < 24) := regs i lo (by omega) (by omega)
  refine ⟨⟨sp.trans k.sp,(r 19 (by decide) (by decide)).trans k.dst,
    (r 20 (by decide) (by decide)).trans k.msg,(r 21 (by decide) (by decide)).trans k.key,
    (regs 29 (by decide) (by decide) (by decide)).trans k.fp,?_,mem.symm ▸ k.saved,?_⟩,
    ?_,(r 23 (by decide) (by decide)).trans k.data⟩
  · intro j lo hi
    exact (regs j (by omega) (by omega) (by omega)).trans (k.regs j lo hi)
  · rw [mem]; exact k.frame
  · exact (congrArg low (r 22 (by decide) (by decide))).trans k.flag

theorem prologue (im : Image E base) (a : Start E c) :
    Contract E (pcAt base 0) (pcAt base 13) (atSnap c.s₀ c.init) (holds c.s₀ (DecodeArgs c)) := by
  obtain ⟨_,_,_,_,flag,data,out,src,_⟩ := arguments base c.init.g c.init.sp c.init.fl c.init.V
  exact establish (block0 E im.good im.det c.s₀ base c.init.g c.init.sp c.init.fl c.init.V
    im.code (access _ _ _ _ _ a.slots)) ⟨⟨entry base a,flag,data⟩,out,src⟩

theorem check (im : Image E base) {x : Limbs4} {ov : Bool} (h : Value c t x ov)
    (out : t.g[0] = bit ov) :
    Contract E (pcAt base 14) (pcAt base 17) (atSnap c.s₀ t) (holds c.s₀ (CheckArgs c x ov)) := by
  obtain ⟨one,ok,ptr⟩ := checkArgs base t.g t.sp t.fl t.V ov out
  exact establish (block1 E im.good im.det c.s₀ base t.g t.sp t.fl t.V im.code ⟨trivial⟩)
    ⟨⟨h.toKept.pass rfl rfl (checkRegs base t.g t.sp t.fl t.V),h.bytes,h.valid,h.accepts⟩,
      one,ok,ptr.trans (congrArg (· + 104#64) h.sp)⟩

theorem branch (im : Image E base) (a : Start E c) (h : Tested c t)
    (cont : Contract E (pcAt base 21) (pcAt base 122) (holds c.s₀ (Accepted c)) (holds c.s₀ (Exit c))) :
    Contract E (pcAt base 18) (pcAt base 122) (atSnap c.s₀ t) (holds c.s₀ (Exit c)) := by
  obtain ⟨ov,z,val,one,ok,valid,_⟩ := h.result
  have flag := reject base t.g t.sp t.fl t.V ov z val one ok
  have k : Kept c (block2_out base t.g t.sp t.fl t.V) :=
    h.toKept.pass rfl rfl (fun j lo _ _ => branchRegs base t.g t.sp t.fl t.V j lo)
  cases e : ov || z with
  | true =>
    exact Contract.seq (block2_taken E im.good im.det c.s₀ base t.g t.sp t.fl t.V
      im.code ⟨trivial⟩ (branchLow im 41 (by decide) (by decide +kernel)) (flag.trans e))
      (fail im a k.toStable)
  | false =>
    exact Contract.seq (establish (block2_fall E im.good im.det c.s₀ base t.g t.sp t.fl t.V
      im.code ⟨trivial⟩ (branchLow im 41 (by decide) (by decide +kernel)) (flag.trans e))
      (show Accepted c _ from ⟨k,valid e⟩)) cont

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.Key
end
