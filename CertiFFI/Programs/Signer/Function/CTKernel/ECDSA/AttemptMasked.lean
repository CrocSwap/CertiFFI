/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptMask
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prologue

/-! Compute the output mask, the success byte, and the serialization pointers. -/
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

open V (put putPair offPair outside afterLow band)

variable (base : BitVec 64) (t : StateSnap) (y : BitVec 32) (r x : Limbs4)

attribute [local simp] b18_g_77 b18_g_78 b18_g_79 b18_g_80 b18_g_81 b18_g_82 b18_g_83 b18_g_84 b18_g_85 b18_g_86 b18_g_87 b18_g_88 b18_g_89 b18_g_90 b18_g_91 b18_g_94 b18_g_95 b18_g_96 b18_g_98 b18_g_99 b18_g_100 b18_g_101 b18_g_103 b18_g_104
  LogicalShift.And.operands LogicalShift.Eor.operands

private theorem store (g : Vector (BitVec 64) 31) (i : BitVec 5) (hi : i.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 i (IsaWitness.Release.Export.KitL1.onGpr g) = g[i.toNat] := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData,IsaWitness.Release.Export.KitL1.onGpr,Nat.ne_of_lt hi,hi]

open V (delta)
def status (t : StateSnap) : BitVec 64 :=
  ((t.g[24] &&& t.g[22]) &&& (t.g[23] &&& t.g[25])) &&&
    ((t.g[26] &&& t.g[27]) &&& t.g[28])

def maskScalar (a : Limbs4) (b : BitVec 64) : Limbs4 :=
  ⟨a.d0 &&& b,a.d1 &&& b,a.d2 &&& b,a.d3 &&& b⟩

def writeByte (w : Walk.Bytes) (p : BitVec 64) (x : BitVec 8) :=
  Walk.patch w p 1 (fun _ => x)

private theorem storeByte (g : Vector (BitVec 64) 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 8 8#5 (IsaWitness.Release.Export.KitL1.onGpr g) = (g[8]).setWidth 8 := by
  simp [IsaWitness.Forms.Impl.LdstKit.storeData,IsaWitness.Release.Export.KitL1.onGpr]
  rfl

private theorem short (w : Walk.Bytes) (p : BitVec 64) (x : BitVec 8) :
    Walk.patch w p 1 (fun j => x.extractLsb' (8*j) 8) = writeByte w p x := by
  funext q
  unfold writeByte Walk.patch
  split
  · rename_i h
    rw [show (q-p).toNat = 0 by omega]
    simp
  · rfl

private theorem neg (g : Vector (BitVec 64) 31) :
    (AddSubShift.result false true ⟨1#1,0#2,8#5,0#6,31#5,22#5⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      0#64 - g[8] := Scalar.SnapEval.subShiftG_xzr_val g 8 22 (by decide)

theorem maskValue :
    (masked base t y r x).g[22] = 0#64 - status t := by
  simp (disch := decide) [masked,block18_out,neg,band,read64,status]

theorem maskPointer (fp : t.g[29] = t.sp + 400#64) :
    (masked base t y r x).g[0] = t.g[19] + 1#64 ∧
    (masked base t y r x).g[1] = t.sp + 264#64 ∧
    (masked base t y r x).g[19] = t.g[19] ∧
    (masked base t y r x).g[29] = t.g[29] := by
  have read (g : Vector (BitVec 64) 31) (pc : BitVec 64) :
      IsaWitness.Release.Export.KitL1.op64U 29#5 (snapRegs pc g t.sp 0#4) = g[29] := rfl
  have out (g : Vector (BitVec 64) 31) (pc : BitVec 64) :
      IsaWitness.Release.Export.KitL1.op64U 19#5 (snapRegs pc g t.sp 0#4) = g[19] := rfl
  simp (disch := decide) [masked,block18_out,IsaWitness.Release.Export.KitL1.addSubImmU_val64,read,out,fp]
  <;> first | rfl | constructor
  all_goals first | rfl | (change t.sp + 400#64 - 136#64 = _; bv_omega)

theorem outputBytePatch (off : BitVec 12) (site : off = 0 ∨ off = 65)
    (g : Vector (BitVec 64) 31) (w : Walk.Bytes) (p : BitVec 64) :
    Walk.patch w p (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrbImmU.dsz ⟨off,19,8⟩))
      (fun j => (Sail.BitVec.castWidth
        (m := IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrbImmU.dsz ⟨off,19,8⟩) * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.StrbImmU.dsz ⟨off,19,8⟩) 8#5
          (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8*j) 8) = writeByte w p (g[8].setWidth 8) := by
  rcases site with rfl | rfl <;>
    change Walk.patch w p 1 (fun j =>
      (IsaWitness.Forms.Impl.LdstKit.storeData 8 8#5 (IsaWitness.Release.Export.KitL1.onGpr g)).extractLsb' (8*j) 8) = _
  all_goals rw [storeByte,short]

theorem statusWrite :
    b18_V_92 base t.g t.sp t.fl t.V y r.d0 r.d1 r.d2 r.d3 x.d0 x.d1 x.d2 x.d3 =
      writeByte t.V t.g[19] ((status t).setWidth 8) := by
  unfold b18_V_92
  rw [outputBytePatch 0 (by decide)]
  simp (disch := decide) [baseOf,read64,band,status,
    show LoadStore.StrbImmU.offset ⟨0#12,19#5,8#5⟩ = 0#64 by decide +kernel]

theorem maskMem (fp : t.g[29] = t.sp + 400#64) :
    (masked base t y r x).V =
      put (put (writeByte t.V t.g[19] ((status t).setWidth 8)) (t.sp + 264#64)
        (maskScalar r (0#64 - status t))) (t.sp + 232#64) (maskScalar x (0#64 - status t)) := by
  simp (disch := decide) [masked,block18_out,b18_V_105,b18_V_102,b18_V_97,b18_V_93,
    statusWrite,baseOf,read64,store,neg,band,fp,addrStp264,addrStp280,addrStp232,addrStp248,
    put,putPair,maskScalar,status]
  <;> simp [BitVec.add_assoc]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
