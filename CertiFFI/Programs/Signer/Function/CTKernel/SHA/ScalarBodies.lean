/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarRead
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarLeaf
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarMath
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScFromBytesBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! Scalar helper call sites and the read and write permissions needed by both leaves. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000


namespace ScalarView
open CertiFFI.Math.Limbs4 Scalar.Math

structure Sites (E : Env) (base scalarBase : BitVec 64) (c : Call) : Prop where
  fromCode : Gen.CtScFromBytesBlocks.CodeAt E scalarBase
  fromLow : (Gen.CtScFromBytesBlocks.pcAt scalarBase 0).toNat < 2 ^ 55
  fromLink : ∃ imm, Link E (pcAt base 12) (Gen.CtScFromBytesBlocks.pcAt scalarBase 0) imm
  input : Reads c.s₀ c.init.g[2]
  wr : ∀ j : Nat, j = 0 ∨ j = 16 →
    WriteNormalOK E c.s₀ (c.sp + 8#64 + BitVec.ofNat 64 j) 16 ∧
    Mem.Store.isAligned (c.sp + 8#64 + BitVec.ofNat 64 j) 8 = true
  toCode : Gen.CtScToBytesBlocks.CodeAt E scalarBase
  toLow : (Gen.CtScToBytesBlocks.pcAt scalarBase 0).toNat < 2 ^ 55
  toLink : ∃ imm, Link E (pcAt base 16) (Gen.CtScToBytesBlocks.pcAt scalarBase 0) imm
  limbs : Reads c.s₀ (c.sp + 8#64)
  out : ∀ j, j < 32 → WriteOK E c.s₀ (c.buf + 65#64 + BitVec.ofNat 64 j) 1

variable {E : Env} {base scalarBase : BitVec 64} {c : Call}

def Saved (t u : StateSnap) :=
  ∀ r (hr : r < 31), 19 ≤ r → u.g[r]'hr = t.g[r]'hr

def DecodeBody (E : Env) (base : BitVec 64) (s₀ : State) :=
  ∀ (v : StateSnap) (b : Bytes 32) (p : BitVec 64),
    v.g[0] = p →
    ReadOK s₀ v.V v.g[1] 16 (pair (get b) 0) →
    ReadOK s₀ v.V (v.g[1] + 16#64) 16 (pair (get b) 16) →
    WriteNormalOK E s₀ p 16 → Mem.Store.isAligned p 8 = true →
    WriteNormalOK E s₀ (p + 16#64) 16 → Mem.Store.isAligned (p + 16#64) 8 = true →
    ∃ u : StateSnap, u.g[0] = (scFromBytes (Reduction.octets b)).2 ∧ Saved v u ∧ u.sp = v.sp ∧
      u.V = store v.V p (scFromBytes (Reduction.octets b)).1 ∧
      Contract E (Gen.CtScFromBytesBlocks.pcAt base 0) (Gen.CtScFromBytesBlocks.pcAt base 40)
        (atSnap s₀ v) (atSnap s₀ u)

def EncodeBody (E : Env) (base : BitVec 64) (s₀ : State) :=
  ∀ (v : StateSnap) (a : Limbs4) (p : BitVec 64),
    v.g[0] = p →
    ReadOK s₀ v.V v.g[1] 16 (a.d1 +++ a.d0) →
    ReadOK s₀ v.V (v.g[1] + 16#64) 16 (a.d3 +++ a.d2) →
    (∀ j, j < 32 → WriteOK E s₀ (p + BitVec.ofNat 64 j) 1) →
    ∃ u : StateSnap, Saved v u ∧ u.sp = v.sp ∧
      (∀ q, 32 ≤ (q - p).toNat → u.V q = v.V q) ∧
      Buffer u.V p (bytes (scToBytes a)) ∧
      Contract E (Gen.CtScToBytesBlocks.pcAt base 0) (Gen.CtScToBytesBlocks.pcAt base 91)
        (atSnap s₀ v) (atSnap s₀ u)

theorem decode (im : Image E base) (sites : Sites E base scalarBase c)
    (body : DecodeBody E scalarBase c.s₀) (t : StateSnap) (h : DecodeArgs c t) :
    Contract E (pcAt base 12) (pcAt base 13) (atSnap c.s₀ t) (holds c.s₀ (Decoded c t)) := by
  let v := linked (pcAt base 12) t
  have eq : v.g[0] = t.g[0] := by simp [v,linked]
  have src : v.g[1] = t.g[1] := by simp [v,linked]
  have rd : Reads c.s₀ t.g[1] := h.input.symm ▸ sites.input
  have lo := rd.input h.bytes 0 (by decide)
  have hi := rd.input h.bytes 16 (by decide)
  rw [BitVec.add_zero] at lo
  have w := sites.wr 0 (.inl rfl)
  have w' := sites.wr 16 (.inr rfl)
  rw [BitVec.add_zero,← h.target] at w
  rw [← h.target] at w'
  obtain ⟨u,_,pres,sp,mem,walk⟩ := body v c.msg t.g[0] eq (by rw [src]; exact lo)
    (by rw [src]; exact hi) w.1 w.2 w'.1 w'.2
  obtain ⟨imm,link⟩ := sites.fromLink
  have ret := sites.fromCode 40 (by decide)
  rw [show Gen.CtScFromBytes.words 40 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  refine invoke (c := c) im 12 (by decide) link (sites.fromCode 0 (by decide)) sites.fromLow ret u
    walk (pres 30 (by decide) (by decide)) ?_ (fun z hz => ⟨⟨hz.sp,hz.regs,hz.same⟩,hz.value⟩)
  refine ⟨written (base := base) (i := 12) u sp pres ?_,?_⟩
  · rw [mem]; exact same _ _ _
  · rw [mem,← value c]; exact scalarAt _ _ _

theorem encode (im : Image E base) (sites : Sites E base scalarBase c)
    (body : EncodeBody E scalarBase c.s₀) (t : StateSnap) (h : EncodeArgs c t) :
    Contract E (pcAt base 16) (pcAt base 17) (atSnap c.s₀ t) (holds c.s₀ (Encoded c t)) := by
  let v := linked (pcAt base 16) t
  have eq : v.g[0] = t.g[0] := by simp [v,linked]
  have src : v.g[1] = t.g[1] := by simp [v,linked]
  have rd : Reads c.s₀ t.g[1] := h.input.symm ▸ sites.limbs
  have val := h.value
  rw [← value c] at val
  obtain ⟨lo,hi⟩ := rd.limbs val
  obtain ⟨u,pres,sp,same,buf,walk⟩ :=
    body v (scFromBytes (Reduction.octets c.msg)).1 t.g[0] eq (by rw [src]; exact lo)
      (by rw [src]; exact hi) (by rw [h.target]; exact sites.out)
  obtain ⟨imm,link⟩ := sites.toLink
  have ret := sites.toCode 91 (by decide)
  rw [show Gen.CtScToBytes.words 91 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  refine invoke (c := c) im 16 (by decide) link (sites.toCode 0 (by decide)) sites.toLow ret u
    walk (pres 30 (by decide) (by decide)) ?_ (fun z hz => ⟨⟨hz.sp,hz.regs,hz.same⟩,hz.value⟩)
  exact ⟨written (base := base) (i := 16) u sp pres same,_,buf,resultBytes c⟩

theorem calls (im : Image E base) (sites : Sites E base scalarBase c)
    (fromBytes : DecodeBody E scalarBase c.s₀) (toBytes : EncodeBody E scalarBase c.s₀) :
    ScalarCalls E base c :=
  ⟨decode im sites fromBytes,encode im sites toBytes⟩

end ScalarView

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
