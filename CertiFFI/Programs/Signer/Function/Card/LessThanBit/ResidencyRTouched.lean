/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ResidencyRFields
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- The VA of an `LdpOffset` (no writeback): base register at `u` plus the offset. -/
def ldpVA (f : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (u : State) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 f.Rn u.regs +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset f

/-- The 16 bytes of an LDP at `va` are EL0-readable (both 8-byte elements). -/
def LdpRes (va : BitVec 64) (u : State) : Prop :=
  ∀ i < 16, (Translate.el0ReadByte? u (va + BitVec.ofNat 64 i)).isSome

/-- **The bytes word `k`'s cycle touches are resident**: the 4 fetch bytes at the PC are
EL0-fetchable, and at the LDP words 0, 1, 12, 15 the 16 load bytes are EL0-readable (the same
addresses as `LdpSite`). -/
def TouchedRes (k : Nat) (u : State) : Prop :=
  (∀ i < 4, (Translate.el0FetchPA? u (u.regs._PC + BitVec.ofNat 64 i)).isSome) ∧
  match k with
  | 0 => LdpRes (ldpVA ldpF0 u) u
  | 1 => LdpRes (ldpVA ldpF1 u) u
  | 12 => LdpRes (ldpVA ldpF12 u) u
  | 15 => LdpRes (ldpVA ldpF15 u) u
  | _ => True

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
