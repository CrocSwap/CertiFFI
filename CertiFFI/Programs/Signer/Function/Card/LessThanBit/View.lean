/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ViewBytes
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.View

The card's fetch obligation from the ABI view: when the function's code image is the body's 140
bytes (`codeBytes`, the little-endian bytes of `words 0 … words 34`) and `CodeAt (abiView u)`
holds, every A64 fetch at the PC `start + 4k` returns `words k` (`fetch_of_view`, the fetch
conjunct of `Ready k u`). The fetch scope `FetchScopeF u` (EL0, AArch64, PC aligned, no single
step, the fetch descriptor in scope) is a hypothesis: it belongs to the S3 bundle.
-/
open IsaWitness.Release.Export.CodeFetchView (hfw_of_codeAt)
open IsaWitness.Release.Export.SvebAbiView (abiView abiView_exec abiView_mem)
open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open IsaWitness.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.SvebAbiView

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false

set_option maxRecDepth 8000 in
theorem codeBytes_length : codeBytes.length = 140 := rfl

set_option maxRecDepth 8000 in
/-- Each word is the `codeWord` of its four bytes in `codeBytes`. -/
theorem codeWord_codeBytes : ∀ k, k < 35 →
    codeWord (codeBytes.getD (4 * k) 0) (codeBytes.getD (4 * k + 1) 0)
      (codeBytes.getD (4 * k + 2) 0) (codeBytes.getD (4 * k + 3) 0) = words k := by
  intro k hk
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | 27, _ => rfl
  | 28, _ => rfl
  | 29, _ => rfl
  | 30, _ => rfl
  | 31, _ => rfl
  | 32, _ => rfl
  | 33, _ => rfl
  | 34, _ => rfl
  | _ + 35, h => exact absurd h (by omega)

/-- **The fetch conjunct of `Ready k u` from the view.** -/
theorem fetch_of_view [IsaWitness.ModelIface.Arch.S3Fetch.Facts] {u : State} {base : VA}
    {img : Image} (hc : CodeAt (abiView u) base img) (himg : img.code = codeBytes)
    (hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF u) {k : Nat} (hk : k < 35)
    (hpc : u.regs._PC = img.start base + BitVec.ofNat 64 (4 * k)) :
    ∀ w' sF, (ArmFull.Functions.__FetchInstr u.regs._PC) u = .ok (.__A64, w') sF →
      w' = words k := by
  have hlen : 4 * k + 3 < img.code.length := by rw [himg, codeBytes_length]; omega
  have e : ∀ i (hi : i < img.code.length), img.code[i] = codeBytes.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, ← himg, List.getElem?_eq_getElem hi]
    rfl
  intro w' sF hf
  rw [hfw_of_codeAt (abiView_mem u) (abiView_exec u) hsc hc hlen hpc w' sF hf, e, e, e, e,
    codeWord_codeBytes k hk]

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
