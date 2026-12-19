/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Release.Interface.InstructionBytes

/-!
# `Release.Export.CodeFetchView`: code bytes in the view give the fetched word (D4)

Where the four bytes at `pc` are EL0-readable with values `b0 … b3` and EL0-executable (the fetch
translation succeeds), the EL0 instruction fetch returns the little-endian word of those bytes.
The fetch and the data read share the walk, its output address and its leaf update
(`okResult_fetch_read`), so the fetched byte is the read byte.

* D4a `fetchWord_of_code`: `CodeAtPC s pc b0 b1 b2 b3 → fetchWord? s pc = some (codeWord …)`;
* D4b `hfw_of_code`: under `FetchScopeF s`, every successful `__FetchInstr s.regs._PC` returns that
  word (the card's fetch hypothesis `hfw`).

"Executable at EL0" is the model's own fetch view `(el0FetchPA? s x).isSome`: no new premise.
-/

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

/-- An EL0-readable, EL0-executable byte is the byte the EL0 fetch returns. -/
theorem fetchByte_of_read {s : State} {x : BitVec 64} {b : BitVec 8}
    (hr : el0ReadByte? s x = some b) (hx : (el0FetchPA? s x).isSome) :
    el0FetchByte? s x = some b := by
  unfold el0ReadByte? at hr
  unfold el0FetchPA? at hx
  unfold el0FetchByte?
  rcases hc : cfgAt s x with _ | c
  · simp [hc] at hr
  rcases h2 : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with _ | ⟨p₂, u₂⟩
  · simp [hc, h2] at hr
  rcases h1 : okResult (translate c (memOf s) ⟨true, false, false, true⟩ x) with _ | ⟨p₁, u₁⟩
  · simp [hc, h1] at hx
  obtain ⟨rfl, rfl⟩ :=
    IsaWitness.Cycle.Proof.User.Translation.okResult_fetch_read c (memOf s) x h1 h2
  simp only [hc, h2, Option.bind_eq_bind, Option.bind_some] at hr
  simpa only [hc, fetchAccess, h1, Option.bind_eq_bind, Option.bind_some] using hr

/-- **D4a.** Code bytes in the view give the EL0 fetch word. -/
theorem fetchWord_of_code {s : State} {pc : BitVec 64} {b0 b1 b2 b3 : BitVec 8}
    (h : CodeAtPC s pc b0 b1 b2 b3) : fetchWord? s pc = some (codeWord b0 b1 b2 b3) := by
  obtain ⟨r0, r1, r2, r3, x0, x1, x2, x3⟩ := h
  simp only [fetchWord?, fetchByte_of_read r0 x0, fetchByte_of_read r1 x1,
    fetchByte_of_read r2 x2, fetchByte_of_read r3 x3, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- **D4b.** Under the fetch scope, every successful A64 fetch at the PC returns the word of the
code bytes there (the card's `hfw`). -/
theorem hfw_of_code [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts] {s : State}
    {b0 b1 b2 b3 : BitVec 8} (hsc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF s)
    (h : CodeAtPC s s.regs._PC b0 b1 b2 b3) :
    ∀ w' sF, (ArmFull.Functions.__FetchInstr s.regs._PC) s = .ok (.__A64, w') sF →
      w' = codeWord b0 b1 b2 b3 := by
  obtain ⟨t, ht⟩ := hF.s4_fetchInstr_mapped s hsc _ (fetchWord_of_code h)
  intro w' sF hw
  rw [ht] at hw
  cases hw
  rfl

end CertiFFI.Card.Rules.Release.Export.CodeFetchView
