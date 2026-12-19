/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealScan

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3.Scan.Control
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi

@[expose] def small : AllocLayout := ⟨8, 3, 3, [160, 168]⟩

/-- Word addresses in the fixture. The two live L1 entries share page 128.
The last slot of the second table names page 136. -/
@[expose] def word (a : Nat) : Nat :=
  match a with
  | 8 => 32
  | 32 => 64
  | 48 => 96
  | 64 | 96 => 128
  | 112 => 136
  | 128 | 136 => 192
  | _ => 0

@[expose] def sample (hole : Nat) (flip : Nat) : View where
  pc := 0
  sp := 0
  gpr := fun _ => 0
  vlow := fun _ => 0
  fpcr := 0
  dit := 0
  ssbs := 0
  mem := fun p =>
    let n := p.toNat
    if n = hole then none else
    some (BitVec.ofNat 8 ((if n % 8 = 0 then word n else 0) + if n = flip then 1 else 0))
  readable := fun p => p.toNat != hole
  exec := fun _ => false

@[expose] def full : View :=
  { sample 0 0 with
    readable := fun _ => true
    mem := fun p => some (
      if p.toNat = Facts.miPageMapOff + 4 then 1
      else if p.toNat = 0x100000004 then 2
      else if p.toNat = 0x200000004 then 3
      else if p.toNat = 0x300000000 then 8
      else if p.toNat = SealFacts.maxAddressOff + 6 then 1
      else 0) }

end CertiFFI.Programs.Signer.Runtime.T3.Scan.Control
