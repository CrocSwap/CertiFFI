/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptMath
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Seed

/-! Lay out the status, two big-endian scalars and the recovery byte as a single buffer. -/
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

open SHA.Seed (Segment)
open Scalar.CtScToBytes (patchBytes32)

def pack (x : Octets) : Bytes 32 := Sha.buffer 32 (fun i => ⟨x[i.val]⟩)

theorem packByte (x : Octets) (i : Fin 32) : (byte (pack x) i).toBitVec = x[i.val] := by
  unfold byte pack
  rw [Sha.buffer_get]

theorem packScalar (x : Limbs4) (bound : x.val < scN) :
    pack (scToBytes x) = Drbg.encode x.val := by
  have eq : SHA.Reduction.octets (pack (scToBytes x)) = scToBytes x := by
    apply Vector.ext
    intro i hi
    simp only [SHA.Reduction.octets,Vector.getElem_ofFn,packByte]
  have dec : Drbg.decode (pack (scToBytes x)) = x.val := by
    rw [← SHA.Reduction.decode_vector,eq]
    change be32ToNat (scToBytes x) = x.val
    rw [scToBytes_spec,ScLimbs.toNat_eq_val,Nat.mod_eq_of_lt bound]
  exact (congrArg Drbg.encode dec.symm |>.trans (SHA.Reduction.encode_decode _)).symm

def packet (tag : BitVec 8) (r x : Octets) (recov : BitVec 8) : Bytes 66 :=
  ⟨ByteArray.empty.push ⟨tag⟩ ++ ((pack r).val ++ (pack x).val).push ⟨recov⟩, by
    simp only [ByteArray.size_append,ByteArray.size_push,(pack r).property,(pack x).property]
    rfl⟩

theorem payload (tag : BitVec 8) (r x : Octets) (recov : BitVec 8) :
    (payload65Of66 (packet tag r x recov)).val =
      ((pack r).val ++ (pack x).val).push ⟨recov⟩ := by
  apply ByteArray.extract_append_eq_right (a := ByteArray.empty.push ⟨tag⟩) (by rfl)
  simp only [ByteArray.size_append,ByteArray.size_push,(pack r).property,(pack x).property]
  rfl

theorem packetBuffer {w : Walk.Bytes} {p : BitVec 64} {tag recov : BitVec 8} {r x : Octets}
    (one : w p = some tag) (two : SHA.Buffer w (p + 1#64) (pack r))
    (three : SHA.Buffer w (p + 33#64) (pack x)) (last : w (p + 65#64) = some recov) :
    SHA.Buffer w p (packet tag r x recov) := by
  have front : Segment w p (ByteArray.empty.push ⟨tag⟩) := by
    apply SHA.Seed.Segment.push
    · intro i hi; change i < 0 at hi; omega
    · change w (p + 0#64) = some tag
      simpa using one
  have mid : Segment w (p + 1#64) ((pack r).val ++ (pack x).val) := by
    apply (SHA.Seed.segment two).append
    rw [(pack r).property,BitVec.add_assoc]
    exact SHA.Seed.segment three
  have tail : Segment w (p + 1#64) (((pack r).val ++ (pack x).val).push ⟨recov⟩) := by
    apply mid.push
    rw [ByteArray.size_append,(pack r).property,(pack x).property,BitVec.add_assoc]
    exact last
  have all : Segment w p (packet tag r x recov).val := front.append tail
  intro i
  exact all i.val (by rw [(packet tag r x recov).property]; exact i.isLt)

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
