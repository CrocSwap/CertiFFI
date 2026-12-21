/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Builder
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryWitness
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Secp

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Entry
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

abbrev layout := witnessLayout
abbrev args := witnessArgs
abbrev image := witnessImage
abbrev r := record
abbrev k := kernel

def pa (v : BitVec 64) : Nat := 0x400000000 + v.toNat

def descriptor : Descriptor where
  pc := layout.textBase + BitVec.ofNat 64 layout.envOff
  sp := args.sp0
  gpr := Vector.ofFn witnessX
  key := ⟨pa args.sk,32⟩

def msgBuffer : Buffer := ⟨pa args.msg,32⟩
def seed : State := msgBuffer.install cs (fun _ => 0#8)
def msg : Bytes 32 := mkBytes32 (fun _ => 0#8)
def ctx : Bytes 200 := ⟨ByteArray.mk (Array.replicate 200 0),by simp [ByteArray.size]⟩

def keyBytes (i : Fin 2) (j : Nat) : BitVec 8 :=
  if j = 31 then BitVec.ofNat 8 (i.val + 1) else 0#8

def key (i : Fin 2) : Bytes 32 := mkBytes32 (keyBytes i)
def state (i : Fin 2) : State := descriptor.build seed (keyBytes i)
def F := featureAt (seeReset (descriptor.init seed)).regs

theorem range (i : Fin 2) : 0 < Drbg.decode (key i) ∧ Drbg.decode (key i) < Secp.n :=
  (by decide +kernel : ∀ j : Fin 2, 0 < Drbg.decode (key j) ∧ Drbg.decode (key j) < Secp.n) i

theorem keyRead (i : Fin 2) (j : Fin 32) :
    (state i).mem.get? (pa args.sk + j.val) = some (keyBytes i j.val) :=
  descriptor.readback seed (keyBytes i) j.isLt

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
