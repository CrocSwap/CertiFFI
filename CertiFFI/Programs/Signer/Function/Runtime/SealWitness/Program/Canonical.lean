/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Setup

/-! The synthetic machine has two user entries: the seal root and the entry
of IsCanonical. Both use the same page tables, system registers and image.
The second differs in four data words, which give its 40-byte allocator page
a capacity, one live cell with its owner slot, and a 72-byte argument. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Machine
set_option autoImplicit false

inductive Boot where
  | seal
  | canonical
  deriving DecidableEq

/-- The argument object: header then eight zero limbs. -/
def canonicalArg : VA := 0x20010100
/-- The page's live 40-byte cell and the caller stack slot that owns it. -/
def canonicalLive : VA := 0x200500a0
def canonicalRoot : VA := 0x7000f100
def canonicalPage : VA := 0x20040000

def canonicalWords : List (Nat × VA) :=
  [(0x20040010, 0x0000000300000001), (0x200500a0, 0x0000002800000001),
   (0x20010100, 0x0000004800000000), (0x7000f100, 0x200500a0)]

def canonicalByte (v : VA) : BitVec 8 :=
  match canonicalWords.find? (fun p => decide (p.1 ≤ v.toNat ∧ v.toNat < p.1 + 8)) with
  | some p => octet p.2 (v.toNat - p.1)
  | none => virtualByte v

def dataOf : Boot → VA → BitVec 8
  | .seal => virtualByte
  | .canonical => canonicalByte

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
