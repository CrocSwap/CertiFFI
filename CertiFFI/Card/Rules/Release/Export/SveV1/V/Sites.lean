/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.SveV1.R
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Whilelo
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields
public import IsaWitness.Release.Export.SveV1.Site

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.Libc
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.SveV1.Libc
set_option autoImplicit false
set_option maxRecDepth 16000

/-- The caller supplies the selected instruction and decoded operands.
    No program address or image membership follows from this interface. -/
structure OperandSite (w : BitVec 32) (k : DeltaKey) : Prop where
  selected : IsaWitness.Std.SveV1.Libc.Site w k
  cases :
    (k = .cntb ∧ (w.extractLsb' 0 5).toNat = 6) ∨
    (k = .whilelo ∧ ∃ (rn : BitVec 5) (pd : BitVec 4),
      w = Whilelo.encode ⟨0, 2, 1, rn, pd⟩) ∨
    (k = .ld1bBi ∧ ∃ a : Ld1bBi.Fields, w = Ld1bBi.encode a ∧ a.rn.toNat ≠ 31) ∨
    (k = .st1bBi ∧ ∃ a : St1bBi.Fields, w = St1bBi.encode a ∧
      a.rn.toNat ≠ 31 ∧ St1bBi.width a = 8)

end CertiFFI.Card.Rules.Std.SveV1.Libc
