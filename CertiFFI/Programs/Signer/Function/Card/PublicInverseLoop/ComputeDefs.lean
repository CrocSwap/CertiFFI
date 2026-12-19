/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Labels

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
set_option autoImplicit false

/-- Read register 31 as SP for immediate arithmetic and as zero otherwise. -/
def source (L : PublicBits) (useSP : Bool) (n : BitVec 5) (j : Nat) : Prop :=
  if h : n.toNat < 31 then L.gpr ⟨n.toNat, h⟩ j else useSP = true → L.sp j

/-- Only the selected destination loses its old labels. Writing the zero
register has no effect on the GPR or SP components. -/
def write (L : PublicBits) (useSP : Bool) (d : BitVec 5) (out : Nat → Prop) : PublicBits :=
  { L with
    gpr := fun i => if i.val = d.toNat then out else L.gpr i
    sp := if useSP && d.toNat == 31 then out else L.sp }

def flags (L : PublicBits) (known : Prop) : PublicBits :=
  { L with n := known, z := known, c := known, v := known }

def width (sf : BitVec 1) : Nat := if sf = 1#1 then 64 else 32

/-- A W result has a public high half even when all its inputs are private. -/
def resultBits (sf : BitVec 1) (known : Prop) (j : Nat) : Prop :=
  width sf ≤ j ∨ known

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Compute
