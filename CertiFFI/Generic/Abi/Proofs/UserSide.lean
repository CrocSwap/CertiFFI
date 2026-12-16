/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Proofs.Abi
public import CertiFFI.Generic.Abi.Defs.UserSide
/-!
# The ABI view of a user side: frame laws

The card post says memory and mappings are unchanged (`u'.mem = u.mem`, `u'.map = u.map`). Then
the objects, their readability and the code are kept (`keeps_of_memMap`). `Preserved` reads only
`u.regs` (`preserved_ofUserSide`).
-/
@[expose] public section
namespace CertiFFI.Generic.Abi
open OSWitness.Contract OSWitness.Machine
set_option autoImplicit false

theorem ofUserSide_memAgree {u u' : UserSide} (h : u'.mem = u.mem) (p : VA) (n : Nat) :
    MemAgree (ofUserSide u) (ofUserSide u') p n :=
  MemAgree.of_eq h p n

/-- With memory and mappings unchanged, an object, its readability and the code are kept. -/
theorem keeps_of_memMap {u u' : UserSide} (hm : u'.mem = u.mem) (hp : u'.map = u.map) :
    (∀ p hdr (fields : List UInt64), ObjAt (ofUserSide u) p hdr fields →
      ObjAt (ofUserSide u') p hdr fields) ∧
    (∀ p n, ReadableLeaf (ofUserSide u) p n → ReadableLeaf (ofUserSide u') p n) ∧
    (∀ base img, CodeAt (ofUserSide u) base img → CodeAt (ofUserSide u') base img) := by
  refine ⟨fun p hdr fields h => ObjAt.congr (ofUserSide_memAgree hm _ _) h,
    fun p n h => ReadableLeaf.congr (ofUserSide_memAgree hm _ _) (fun _ _ => ?_) h,
    fun base img h => CodeAt.congr (ofUserSide_memAgree hm _ _) (fun _ _ => ?_) h⟩
  all_goals simp only [ofUserSide, hp]

/-- `Preserved` reads only the registers. -/
theorem preserved_ofUserSide {u u' : UserSide} (h : u'.regs = u.regs) :
    Preserved (ofUserSide u) (ofUserSide u') := by
  simp only [ofUserSide, h]; exact Preserved.refl _

end CertiFFI.Generic.Abi
end
