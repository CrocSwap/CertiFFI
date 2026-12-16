/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Abi.Defs.View
/-!
# ABI vocabulary for function cards (PHASE-C-ARCH §4 pre/post; burn-3 B3). Definitions only.

* Bytes: `readLE v p n`, the little-endian value of the `n` EL0-readable bytes at `p`.
* Lean objects: `ObjAt v p hdr fields`, a boxed object at `p`: an 8-byte header `hdr`, then the
  scalar `UInt64` fields at `p + 8`, `p + 16`, … (little-endian; the one memory encoding of a
  Lean object in the repo, cited by the source specs); `ReadableLeaf v p n`, every byte of the object
  (header and `n` fields) is EL0-readable. The header is a parameter; `LeanHeader` reads the
  Lean 4 runtime layout (`lean_object`: `m_rc` i32, `m_cs_sz` u16, `m_other` u8, `m_tag` u8).
* ELF image at a load base: `Image` (entry offset, length, code bytes), `base` a parameter
  (static-pie, randomized); `CodeAt v base img`: the code bytes are at `base + entry` and their
  pages are EL0-executable.
* AAPCS64: `Preserved v v'`, the callee-saved set X19-X29, SP, D8-D15 (low 64 of V8-V15), FPCR,
  plus PSTATE.DIT and PSTATE.SSBS.
* Return: `RetOutside base img ret`, `ret` is outside `[base + entry, base + entry + len)`;
  `AtEntry v base img ret`, PC is the entry, X30 is `ret`, and `ret` is outside the function.
-/
@[expose] public section
namespace CertiFFI.Generic.Abi
set_option autoImplicit false

/-- `p + k`, for a byte offset `k`. -/
def addr (p : VA) (k : Nat) : VA := p + BitVec.ofNat 64 k

/-! ## Bytes -/

/-- The little-endian value of the `n` bytes at `p`, when each is EL0-readable. -/
def readLE (v : View) (p : VA) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let b ← v.mem p
    let rest ← readLE v (addr p 1) n
    pure (b.toNat + 256 * rest)

/-- The 64-bit word at `p`. -/
def read64 (v : View) (p : VA) : Option (BitVec 64) :=
  (readLE v p 8).map (BitVec.ofNat 64)

/-- Every byte of `[p, p + n)` is EL0-readable: mapped with read permission and read without fault. -/
def Readable (v : View) (p : VA) (n : Nat) : Prop :=
  ∀ k, k < n → v.readable (addr p k) = true ∧ (v.mem (addr p k)).isSome = true

/-- Frame: two views read the same bytes on `[p, p + n)`. -/
def MemAgree (v v' : View) (p : VA) (n : Nat) : Prop :=
  ∀ k, k < n → v'.mem (addr p k) = v.mem (addr p k)

/-! ## Lean objects -/

/-- A boxed Lean constructor object at `p` with NO boxed (pointer) fields: header word `hdr`, then
the scalar `UInt64` fields `fields` (field `i` at `p + 8 + 8 i`). For a constructor with `m` boxed
fields the scalars start after the `m` pointers, at `p + 8 + 8 m + …`; that layout is not covered
here. `Words` (4 × `UInt64`) and `Scalar` are scalar-only. -/
def ObjAt (v : View) (p : VA) (hdr : BitVec 64) (fields : List UInt64) : Prop :=
  read64 v p = some hdr ∧
    ∀ i (h : i < fields.length), read64 v (addr p (8 + 8 * i)) = some fields[i].toBitVec

/-- The object at `p` (header and `n` scalar fields) is EL0-readable: a leaf the function may load. -/
def ReadableLeaf (v : View) (p : VA) (n : Nat) : Prop := Readable v p (8 + 8 * n)

/-- The Lean 4 runtime header fields (`lean_object`, little-endian in the header word). -/
structure LeanHeader where
  rc : BitVec 32
  csSz : BitVec 16
  other : BitVec 8
  tag : BitVec 8

def LeanHeader.word (h : LeanHeader) : BitVec 64 := h.tag ++ h.other ++ h.csSz ++ h.rc

/-! ## The ELF image at a load base -/

/-- A function in the ELF: its entry offset from the load base, its length in bytes, and its code. -/
structure Image where
  entry : Nat
  len : Nat
  code : List (BitVec 8)

/-- The function's entry address at load base `base`. -/
def Image.start (img : Image) (base : VA) : VA := addr base img.entry

/-- `va` lies in the function's text `[base + entry, base + entry + len)`. -/
def Image.InText (img : Image) (base va : VA) : Prop :=
  ∃ k, k < img.len ∧ va = addr (img.start base) k

/-- The image is well formed (`code.length = len`, so `InText` and `RetOutside` cover exactly the
code) and the code bytes are at `base + entry`, in EL0-executable pages. This is stated through the
EL0 read byte and the execute permission. That the instruction fetch of such an address reads the
same physical byte (fetch PA = read PA) belongs to the card's bridge to the cycle theorem (M1b),
not to this vocabulary. -/
def CodeAt (v : View) (base : VA) (img : Image) : Prop :=
  img.code.length = img.len ∧ ∀ k (h : k < img.code.length),
    v.mem (addr (img.start base) k) = some img.code[k] ∧ v.exec (addr (img.start base) k) = true

/-! ## AAPCS64 -/

/-- The callee-saved state is unchanged from `v` to `v'`: X19-X29, SP, D8-D15 (AAPCS64 §6.1.1,
§6.1.2), FPCR (§6.1.2: its control bits are preserved; the whole register is required here), and
PSTATE.DIT and PSTATE.SSBS (the CT join). FPSR's cumulative bits are not preserved. -/
def Preserved (v v' : View) : Prop :=
  (∀ i (h : 19 ≤ i ∧ i ≤ 29), v'.x i (by omega) = v.x i (by omega)) ∧
  v'.sp = v.sp ∧
  (∀ i (h : 8 ≤ i ∧ i ≤ 15), v'.d i (by omega) = v.d i (by omega)) ∧
  v'.fpcr = v.fpcr ∧ v'.dit = v.dit ∧ v'.ssbs = v.ssbs

/-- X0 and X1 hold the two argument pointers. -/
def ArgsIn (v : View) (a b : VA) : Prop := v.x 0 = a ∧ v.x 1 = b

/-! ## Return -/

/-- `ret` is outside the function's text. -/
def RetOutside (base : VA) (img : Image) (ret : VA) : Prop := ¬ img.InText base ret

/-- Function entry: PC is the entry, X30 holds the return address, which is outside the function. -/
def AtEntry (v : View) (base : VA) (img : Image) (ret : VA) : Prop :=
  v.pc = img.start base ∧ v.x 30 = ret ∧ RetOutside base img ret

end CertiFFI.Generic.Abi
end
