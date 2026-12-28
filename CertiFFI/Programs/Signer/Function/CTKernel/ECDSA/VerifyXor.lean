/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Bodies
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Key
public import CertiFFI.Math.Limbs4

/-! The two STPs overwrite the reduced coordinate with its XOR against r.
The second coordinate load must survive the first store. -/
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

open CertiFFI.Math.Limbs4

def diff (x r : Limbs4) : Limbs4 :=
  ⟨x.d0 ^^^ r.d0,x.d1 ^^^ r.d1,x.d2 ^^^ r.d2,x.d3 ^^^ r.d3⟩

def putPair (v : Walk.Bytes) (p a b : BitVec 64) : Walk.Bytes :=
  Walk.patch v p 16 (fun j => (IsaWitness.Release.Export.KitStp.stpLE a b).extractLsb' (8*j) 8)

def put (v : Walk.Bytes) (p : BitVec 64) (a : Limbs4) : Walk.Bytes :=
  putPair (putPair v p a.d0 a.d1) (p + 16#64) a.d2 a.d3

structure Reads (s : State) (v : Walk.Bytes) (p : BitVec 64) (a : Limbs4) : Prop where
  lo : ReadOK s v p 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d0 a.d1)
  hi : ReadOK s v (p + 16#64) 16 (IsaWitness.Release.Export.SvebM1b.pair16 a.d2 a.d3)

variable {E : Env} {s : State} {p : BitVec 64} {v : Walk.Bytes}

theorem afterLow {d : BitVec 128} (a b : BitVec 64)
    (h : ReadOK s v (p + 16#64) 16 d) :
    ReadOK s (putPair v p a b) (p + 16#64) 16 d := by
  refine ⟨?_,h.normal,h.low⟩
  intro j hj
  refine Eq.trans ?_ (h.bytes j hj)
  unfold putPair Walk.patch
  rw [ite_eq_right]
  rw [BitVec.add_assoc,show p + (16#64 + BitVec.ofNat 64 j) - p = 16#64 + BitVec.ofNat 64 j by bv_omega,BitVec.toNat_add,BitVec.toNat_ofNat]
  change ¬ (16 + j % 2^64) % 2^64 < 16
  omega

variable (base : BitVec 64) (t : StateSnap) (x r : Limbs4)

def xorOut := block19_out base t.g t.sp t.fl t.V r.d0 r.d1 x.d0 x.d1 r.d2 r.d3 x.d2 x.d3

attribute [local simp] b19_g_80 b19_g_81 b19_g_82 b19_g_83 b19_g_84 b19_g_85
  b19_g_87 b19_g_88 b19_g_89 LogicalShift.Eor.operands

private theorem store (g : Vector (BitVec 64) 31) (i : BitVec 5) (hi : i.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 i (IsaWitness.Release.Export.KitL1.onGpr g) = g[i.toNat] := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData,IsaWitness.Release.Export.KitL1.onGpr,Nat.ne_of_lt hi,hi]

private theorem eor (g : Vector (BitVec 64) 31) (d n m : BitVec 5) :
    (LogicalShift.result .LogicalOp_EOR false ⟨1#1,d,n,m,0#2,0#6⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      IsaWitness.Release.Export.KitL1.rd64G n g ^^^ IsaWitness.Release.Export.KitL1.rd64G m g := by
  change IsaWitness.Release.Export.KitL1.rd64G n g ^^^ (IsaWitness.Release.Export.KitL1.rd64G m g <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero]

private theorem addrLdp304 (sp : BitVec 64) :
    sp + 432#64 + LoadStore.LdpOffset.offset ⟨1#1,112#7,11#5,29#5,10#5⟩ =
      sp + 304#64 := by
  change sp + 432#64 + (-128#64) = _
  bv_omega

private theorem addrStp304 (sp : BitVec 64) :
    sp + 432#64 + LoadStore.StpOffset.offset ⟨1#1,112#7,9#5,29#5,8#5⟩ =
      sp + 304#64 := by
  change sp + 432#64 + (-128#64) = _
  bv_omega

private theorem addrLdp320 (sp : BitVec 64) :
    sp + 432#64 + LoadStore.LdpOffset.offset ⟨1#1,114#7,8#5,29#5,12#5⟩ =
      sp + 304#64 + 16#64 := by
  change sp + 432#64 + (-112#64) = _
  bv_omega

private theorem addrStp320 (sp : BitVec 64) :
    sp + 432#64 + LoadStore.StpOffset.offset ⟨1#1,114#7,8#5,29#5,10#5⟩ =
      sp + 304#64 + 16#64 := by
  change sp + 432#64 + (-112#64) = _
  bv_omega

private theorem addrLdp336 (sp : BitVec 64) :
    sp + 432#64 + LoadStore.LdpOffset.offset ⟨1#1,116#7,9#5,29#5,8#5⟩ =
      sp + 336#64 := by
  change sp + 432#64 + (-96#64) = _
  bv_omega

private theorem addrLdp352 (sp : BitVec 64) :
    sp + 432#64 + LoadStore.LdpOffset.offset ⟨1#1,118#7,11#5,29#5,10#5⟩ =
      sp + 336#64 + 16#64 := by
  change sp + 432#64 + (-80#64) = _
  bv_omega

theorem xorMem (fp : t.g[29] = t.sp + 432#64) :
    (xorOut base t x r).V = put t.V (t.sp + 304#64) (diff x r) := by
  simp (disch := decide) [xorOut,block19_out,b19_V_90,b19_V_86,baseOf,read64,store,eor,
    fp,addrStp304,addrStp320,put,putPair,diff]

theorem xorArgs (fp : t.g[29] = t.sp + 432#64) :
    (xorOut base t x r).g[0] = t.sp + 304#64 := by
  have read (g : Vector (BitVec 64) 31) (pc : BitVec 64) :
      IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g t.sp 0#4) = g[29] := rfl
  simp (disch := decide) [xorOut,block19_out,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read,fp]
  change t.sp + 432#64 - 128#64 = _
  bv_omega

theorem xorRegs (i : Fin 31) (lo : 19 ≤ i.val) :
    (xorOut base t x r).g[i.val] = t.g[i.val] := by
  simp (disch := omega) [xorOut,block19_out]

theorem xorRun (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (fp : t.g[29] = t.sp + 432#64)
    (rx : Reads s t.V (t.sp + 304#64) x) (rr : Reads s t.V (t.sp + 336#64) r)
    (w : WriteNormalOK E s (t.sp + 304#64) 16)
    (a : Mem.Store.isAligned (t.sp + 304#64) 8 = true)
    (w' : WriteNormalOK E s (t.sp + 304#64 + 16#64) 16)
    (a' : Mem.Store.isAligned (t.sp + 304#64 + 16#64) 8 = true) :
    Contract E (pcAt base 79) (pcAt base 90) (atSnap s t) (atSnap s (xorOut base t x r)) := by
  apply block19 E good det s base t.g t.sp t.fl t.V r.d0 r.d1 x.d0 x.d1 r.d2 r.d3 x.d2 x.d3 code
  constructor <;> simp (disch := decide) [baseOf,read64,fp,addrLdp304,addrLdp320,
    addrLdp336,addrLdp352,addrStp304,addrStp320,b19_V_86]
  · exact rr.lo
  · exact rx.lo
  · exact rr.hi
  · exact w
  · exact a
  · exact afterLow _ _ rx.hi
  · exact w'
  · exact a'

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
