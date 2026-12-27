/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.InstructionFetchView
public import IsaWitness.UserView.Interface.AbiImageFacts

open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section

namespace CertiFFI.Card.Rules.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

/-! ## D4c: from the ABI view's `CodeAt` to the fetch word

Stated for any `Abi.View` whose `mem` is the EL0 read view and whose `exec` is the EL0 fetch view
(`Release.Export.SvebAbiView.abiView` is one: `abiView_mem`, `abiView_exec`, both `rfl`). -/

open IsaWitness.Std.UserView.Abi in
private theorem addr_succ (p : VA) (k j : Nat) : addr p (k + j) = addr p k + BitVec.ofNat 64 j := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

open IsaWitness.Std.UserView.Abi in
/-- **D4c.** Four consecutive code bytes of `img` (from byte `k`) give `CodeAtPC` at their
address. -/
theorem codeAtPC_of_codeAt {s : State} {v : View}
    (hmem : ∀ va, v.mem va = el0ReadByte? s va)
    (hexec : ∀ va, v.exec va = (el0FetchPA? s va).isSome)
    {base : VA} {img : Image} (hc : CodeAt v base img) {k : Nat}
    (hk : k + 3 < img.code.length) :
    CodeAtPC s (addr (img.start base) k) (img.code[k]'(by omega)) (img.code[k + 1]'(by omega))
      (img.code[k + 2]'(by omega)) (img.code[k + 3]) := by
  obtain ⟨_, hb⟩ := hc
  have at' : ∀ j (hj : k + j < img.code.length),
      el0ReadByte? s (addr (img.start base) k + BitVec.ofNat 64 j) = some (img.code[k + j]) ∧
        (el0FetchPA? s (addr (img.start base) k + BitVec.ofNat 64 j)).isSome := by
    intro j hj
    obtain ⟨h1, h2⟩ := hb (k + j) hj
    rw [addr_succ] at h1 h2
    exact ⟨(hmem _).symm.trans h1, (hexec _).symm.trans h2⟩
  have a0 := at' 0 (by omega)
  have a1 := at' 1 (by omega)
  have a2 := at' 2 (by omega)
  have a3 := at' 3 hk
  simp only [Nat.add_zero, BitVec.add_zero] at a0 a1 a2 a3
  exact ⟨a0.1, a1.1, a2.1, a3.1, a0.2, a1.2, a2.2, a3.2⟩

open IsaWitness.Std.UserView.Abi in
/-- **D4c, card form.** At a PC inside the image's code, every successful A64 fetch returns the
word of the four code bytes there. `k` is any index with `k + 3 < len`: the PC's alignment comes
from `FetchScopeF` (PC mod 4 = 0), not from `CodeAt`; at a misaligned PC the fetch faults and no
card claim applies. -/
theorem hfw_of_codeAt [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts] {s : State} {v : View}
    (hmem : ∀ va, v.mem va = el0ReadByte? s va)
    (hexec : ∀ va, v.exec va = (el0FetchPA? s va).isSome)
    (hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF s)
    {base : VA} {img : Image} (hc : CodeAt v base img) {k : Nat}
    (hk : k + 3 < img.code.length) (hpc : s.regs._PC = addr (img.start base) k) :
    ∀ w' sF, (ArmFull.Functions.__FetchInstr s.regs._PC) s = .ok (.__A64, w') sF →
      w' = codeWord (img.code[k]'(by omega)) (img.code[k + 1]'(by omega))
        (img.code[k + 2]'(by omega)) (img.code[k + 3]) :=
  hfw_of_code hsc (hpc ▸ codeAtPC_of_codeAt hmem hexec hc hk)

end CertiFFI.Card.Rules.Release.Export.CodeFetchView
