/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScFromBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScToBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.ScalarBodies

/-! Connect both scalar postconditions to the relocated calls at instructions 12 and 16. -/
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
open Scalar.CtScToBytes

variable {E : Env} {base scalarBase : BitVec 64} {c : Call}

theorem fromBytes {s₀ : State} (good : E.Safe) (det : CodeDet E.code)
    (code : Gen.CtScFromBytesBlocks.CodeAt E scalarBase) :
    DecodeBody E scalarBase s₀ := by
  intro v b p dest lo hi wr0 al0 wr1 al1
  obtain ⟨g,fl,out,reg,walk⟩ := Scalar.CtScFromBytes.ct_sc_from_bytes_contract E good
    det s₀ scalarBase code v.g v.sp v.fl v.V p v.g[1] (Reduction.octets b)
    dest rfl lo hi wr0 al0 wr1 al1
  exact ⟨⟨g,v.sp,fl,store v.V p (Scalar.Math.scFromBytes (Reduction.octets b)).1⟩,
    out,reg,rfl,rfl,walk⟩

theorem toBytes (im : Image E base) (sites : Sites E base scalarBase c) :
    EncodeBody E scalarBase c.s₀ := by
  intro v a p dest lo hi wr
  obtain ⟨g,fl,reg,walk⟩ := ct_sc_to_bytes_contract E im.good im.det c.s₀ scalarBase sites.toCode
    v.g v.sp v.fl v.V p v.g[1] a dest rfl lo hi wr
  refine ⟨⟨g,v.sp,fl,patchBytes32 v.V p (Scalar.Math.scToBytes a)⟩,reg,rfl,?_,?_,walk⟩
  · intro q far
    exact ite_eq_right (Nat.not_lt.mpr far)
  · intro i
    simp only [patchBytes32,Walk.patch,bytes,byte,Sha.buffer_get]
    have eq : (p + BitVec.ofNat 64 i.val - p).toNat = i.val := by
      simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
      omega
    rw [eq,ite_eq_left i.isLt]
    simp

theorem scalarCalls (im : Image E base) (sites : Sites E base scalarBase c) : ScalarCalls E base c :=
  calls im sites (fromBytes im.good im.det sites.fromCode) (toBytes im sites)

/-- All six calls use code and memory premises, including the two scalar leaves. -/
theorem returns {w : BitVec 32} (im : Image E base) (start : Start E c)
    (sites : Sites E base scalarBase c)
    (key : Copy.Access E c.s₀ c.init.g[1] (c.buf + 33#64) 32)
    (data : c.data.isSome → Copy.Access E c.s₀ c.init.g[3] (c.buf + 97#64) 32)
    (writes : Writes E c) (copy : Copy.Access E c.s₀ c.dst c.buf 32)
    (tag : WriteOK E c.s₀ (c.sp + 79#64) 1) (engine : Engine E base c)
    (ret : E.code (pcAt base 86) (Gen.CtRfc6979Init.words 86))
    (resume : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55) :
    Contract E (pcAt base 0) c.init.g[30] (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) :=
  Init.returns im ⟨start,scalarCalls im sites,key,data,writes,copy,tag,engine⟩ ret resume low

end ScalarView

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
