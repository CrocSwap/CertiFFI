/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi

@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- A function in an ELF: entry offset from the load base, length in bytes, and code. -/
structure Image where
  entry : Nat
  len : Nat
  code : List (BitVec 8)

/-- The function's entry address at load base `base`. -/
def Image.start (img : Image) (base : VA) : VA := addr base img.entry

/-- `va` lies in the function's text `[base + entry, base + entry + len)`. -/
def Image.InText (img : Image) (base va : VA) : Prop :=
  ∃ k, k < img.len ∧ va = addr (img.start base) k

/-- The image is well formed (`code.length = len`) and its code bytes are at `base + entry`, in
EL0-executable pages. -/
def CodeAt (v : View) (base : VA) (img : Image) : Prop :=
  img.code.length = img.len ∧ ∀ k (h : k < img.code.length),
    v.mem (addr (img.start base) k) = some img.code[k] ∧ v.exec (addr (img.start base) k) = true

/-- The callee-saved state is unchanged from `v` to `v'`. -/
def Preserved (v v' : View) : Prop :=
  (∀ i : Fin 31, 19 ≤ i.val → i.val ≤ 29 → v'.gpr i = v.gpr i) ∧
  v'.sp = v.sp ∧
  (∀ i : Fin 32, 8 ≤ i.val → i.val ≤ 15 → v'.d i = v.d i) ∧
  v'.fpcr = v.fpcr ∧ v'.dit = v.dit ∧ v'.ssbs = v.ssbs

/-- X0 and X1 hold the two argument pointers. -/
def ArgsIn (v : View) (a b : VA) : Prop := v.gpr 0 = a ∧ v.gpr 1 = b

/-- `ret` is outside the function's text. -/
def RetOutside (base : VA) (img : Image) (ret : VA) : Prop := ¬ img.InText base ret

/-- Function entry: PC is the entry, X30 holds the return address, outside the function. -/
def AtEntry (v : View) (base : VA) (img : Image) (ret : VA) : Prop :=
  v.pc = img.start base ∧ v.gpr 30 = ret ∧ RetOutside base img ret

/-- SP is 16-byte aligned, as AAPCS64 §6.2.3 requires at a public interface (reviewer-2 LOW-1).
A card whose callee builds a stack frame takes it at entry; it is not part of `AtEntry`. -/
def SpAligned (v : View) : Prop := v.sp.toNat % 16 = 0

/-- The laws of the vocabulary; the instance is `UserView.Export.Abi`. -/
class Laws : Prop where
  preserved_refl : ∀ (v : View), Preserved v v
  preserved_symm : ∀ {v v' : View}, Preserved v v' → Preserved v' v
  preserved_trans : ∀ {v₁ v₂ v₃ : View}, Preserved v₁ v₂ → Preserved v₂ v₃ → Preserved v₁ v₃
  preserved_of_regs : ∀ {v v' : View}, (∀ i : Fin 31, 19 ≤ i.val → v'.gpr i = v.gpr i) →
    v'.sp = v.sp → (∀ i : Fin 32, 8 ≤ i.val → i.val ≤ 15 → v'.vlow i = v.vlow i) →
    v'.fpcr = v.fpcr → v'.dit = v.dit → v'.ssbs = v.ssbs → Preserved v v'
  memAgree_of_eq : ∀ {v v' : View}, v'.mem = v.mem → ∀ p n, MemAgree v v' p n
  memAgree_mono : ∀ {v v' : View} {p : VA} {n : Nat}, MemAgree v v' p n →
    ∀ q m, q + m ≤ n → MemAgree v v' (addr p q) m
  readLE_congr : ∀ {v v' : View} (p : VA) (n : Nat), MemAgree v v' p n →
    readLE v' p n = readLE v p n
  read64_congr : ∀ {v v' : View} {p : VA}, MemAgree v v' p 8 → read64 v' p = read64 v p
  readable_congr : ∀ {v v' : View} {p : VA} {n : Nat}, MemAgree v v' p n →
    (∀ k, k < n → v'.readable (addr p k) = v.readable (addr p k)) →
    Readable v p n → Readable v' p n
  codeAt_congr : ∀ {v v' : View} {base : VA} {img : Image},
    MemAgree v v' (img.start base) img.code.length →
    (∀ k, k < img.code.length →
      v'.exec (addr (img.start base) k) = v.exec (addr (img.start base) k)) →
    CodeAt v base img → CodeAt v' base img
  addr_add : ∀ (p : VA) (q k : Nat), addr (addr p q) k = addr p (q + k)
  ne_ret_of_inText : ∀ {base ret va : VA} {img : Image}, img.InText base va →
    RetOutside base img ret → va ≠ ret
  start_inText : ∀ (base : VA) (img : Image), 0 < img.len → img.InText base (img.start base)
  atEntry_pc_ne_ret : ∀ {v : View} {base ret : VA} {img : Image}, AtEntry v base img ret →
    0 < img.len → v.pc ≠ ret

end CertiFFI.Card.Rules.Std.UserView.Abi
