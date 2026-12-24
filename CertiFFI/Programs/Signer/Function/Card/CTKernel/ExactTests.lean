/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelExact
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Slices

/-! Results that `CtSignExact` must refuse, and that it can hold with and without a winner. `CtSignExact` ALONE accepts x0 = 2, or
other bytes than zero, when no candidate wins; `CtSignPost` beside it in `CtSignExactResult` refuses both. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel
open CertiFFI.Card.Contract
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

variable {r : LaunchRecord} {L : CtKernelLayout} {a : CtSignArgs} {es : EcdsaSpec}
  {i : CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inputs}

/-- The buffer holds one value: two readings are equal. -/
theorem readSig65_unique {p : LinuxK × State} {b b' : Bytes 65} (h : readSig65 r a p b) (h' : readSig65 r a p b') :
    b = b' := by
  apply KernelLayout.bytes_ext
  intro j
  rw [← byte_get b j, ← byte_get b' j]
  have e := congrArg BitVec.toNat (Option.some.inj ((h j).symm.trans (h' j)))
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _), Nat.mod_eq_of_lt (UInt8.toNat_lt _)] at e
  exact UInt8.toNat_inj.mp e

variable {l : LinuxK} {t : State}

/-- x0 = 1, but the bytes are the signature of a LATER usable candidate `j₂`, while `j₁` was the first usable one.
`ne` is needed: if both candidates gave the same 65 bytes, nobody could see a difference.
`_later` and `_v₂` only describe the case; the proof does not use them. No example with `b₁ ≠ b₂` is given. -/
theorem second_candidate_fails (u : PayloadUnique es) {j₁ j₂ : Nat} {b₁ b₂ : Bytes 65} (_later : j₁ < j₂)
    (first : ∀ m < j₁, ¬ i.Acceptable es m)
    (v₁ : es.attemptValid i.ctx i.sk i.msg (i.nonce j₁) b₁) (_v₂ : es.attemptValid i.ctx i.sk i.msg (i.nonce j₂) b₂)
    (ne : b₁ ≠ b₂) (one : t.regs.gpr[0] = 1#64) (bytes : readSig65 r a (l, t) b₂) : ¬ CtSignExact r a es i l t := by
  intro h
  obtain ⟨j, b, w⟩ := h.1.mp one
  have hb : b = b₂ := readSig65_unique (h.2 j b w) bytes
  obtain ⟨_, _, earlier, valid, _⟩ := w
  have hj : j = j₁ := by
    rcases Nat.lt_trichotomy j j₁ with c | c | c
    · exact absurd ⟨b, valid⟩ (first j c)
    · exact c
    · exact absurd ⟨b₁, v₁⟩ (earlier j₁ c)
  subst hj
  exact ne ((u _ _ _ _ _ _ v₁ valid).trans hb)

/-- x0 = 1, but the buffer holds other bytes than the winner's. -/
theorem other_bytes_fail {j : Nat} {b b' : Bytes 65} (w : i.Wins es j b) (ne : b ≠ b')
    (bytes : readSig65 r a (l, t) b') : ¬ CtSignExact r a es i l t :=
  fun h => ne (readSig65_unique (h.2 j b w) bytes)

/-- The same without a reading: the buffer does not hold the winner's bytes, for example because it is not mapped. -/
theorem missing_bytes_fail {j : Nat} {b : Bytes 65} (w : i.Wins es j b) (no : ¬ readSig65 r a (l, t) b) :
    ¬ CtSignExact r a es i l t := fun h => no (h.2 j b w)

/-- A refusal although a candidate wins. `CtSignPost` alone allows this. -/
theorem needless_refusal_fails {j : Nat} {b : Bytes 65} (w : i.Wins es j b) (zero : t.regs.gpr[0] = 0#64) :
    ¬ CtSignExact r a es i l t :=
  fun h => absurd (zero.symm.trans (h.1.mpr ⟨j, b, w⟩)) (by decide)

/-- The first usable candidate fails the self-check, the program goes on and signs with another one. -/
theorem skipping_a_rejected_candidate_fails (u : PayloadUnique es) {j₁ : Nat} {b₁ : Bytes 65}
    (first : ∀ m < j₁, ¬ i.Acceptable es m) (v₁ : es.attemptValid i.ctx i.sk i.msg (i.nonce j₁) b₁)
    (bad : es.verifyKeyOk i.sk i.msg (sig64Of65 b₁) = false) (one : t.regs.gpr[0] = 1#64) :
    ¬ CtSignExact r a es i l t := by
  intro h
  obtain ⟨j, b, _, _, earlier, valid, good⟩ := h.1.mp one
  have hj : j = j₁ := by
    rcases Nat.lt_trichotomy j j₁ with c | c | c
    · exact absurd ⟨b, valid⟩ (first j c)
    · exact c
    · exact absurd ⟨b₁, v₁⟩ (earlier j₁ c)
  subst hj
  rw [u _ _ _ _ _ _ valid v₁, bad] at good
  exact absurd good (by decide)

/-- Success with an invalid key. -/
theorem invalid_key_fails (bad : es.secretValid i.sk = false) (one : t.regs.gpr[0] = 1#64) :
    ¬ CtSignExact r a es i l t := by
  intro h
  obtain ⟨_, _, key, _⟩ := h.1.mp one
  rw [bad] at key
  exact absurd key (by decide)

/-- Success although no candidate wins (none of the 256 is usable, or the first usable one is rejected). -/
theorem success_without_winner_fails (none : ¬ ∃ j b, i.Wins es j b) (one : t.regs.gpr[0] = 1#64) :
    ¬ CtSignExact r a es i l t := fun h => none (h.1.mp one)

/-! The statement can hold, on both sides. -/

/-- With a winner: x0 = 1 and the winner's bytes are enough. -/
theorem ctSignExact_of_win (u : PayloadUnique es) {j : Nat} {b : Bytes 65} (w : i.Wins es j b)
    (one : t.regs.gpr[0] = 1#64) (bytes : readSig65 r a (l, t) b) : CtSignExact r a es i l t := by
  refine ⟨⟨fun _ => ⟨j, b, w⟩, fun _ => one⟩, fun j' b' w' => ?_⟩
  obtain ⟨_, rfl⟩ := w.unique u w'
  exact bytes

/-- Without a winner: x0 = 0 is enough. -/
theorem ctSignExact_of_none (none : ¬ ∃ j b, i.Wins es j b) (zero : t.regs.gpr[0] = 0#64) : CtSignExact r a es i l t :=
  ⟨⟨fun one => absurd (zero.symm.trans one) (by decide), fun w => absurd w none⟩, fun j b w => absurd ⟨j, b, w⟩ none⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel

namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign

/-- The first candidate wins as soon as it is usable and passes the self-check. -/
theorem Inputs.wins_first {a : Inputs} {es : EcdsaSpec} {b : Bytes 65} (key : es.secretValid a.sk = true)
    (valid : es.attemptValid a.ctx a.sk a.msg (a.nonce 0) b)
    (good : es.verifyKeyOk a.sk a.msg (sig64Of65 b) = true) : a.Wins es 0 b :=
  ⟨key, by decide, fun m hm => absurd hm (Nat.not_lt_zero m), valid, good⟩

/-- A specification, not the curve, for which every input has a winner. It shows that `Wins` and `PayloadUnique` do not
contradict each other. It says nothing about secp256k1. -/
def toySpec : EcdsaSpec where
  secretValid := fun _ => true
  attemptValid := fun _ _ _ _ b => b = zeroBytes 65
  verifyKeyOk := fun _ _ _ => true
  verifySound := fun _ _ _ => True
  verifyKey_sound := fun _ _ _ _ => trivial

theorem toy_wins (a : Inputs) : a.Wins toySpec 0 (zeroBytes 65) := Inputs.wins_first rfl rfl rfl
theorem toy_unique : PayloadUnique toySpec := fun _ _ _ _ _ _ h h' => Eq.trans h (Eq.symm h')

/-- For the curve, the first candidate wins if `out` is its payload (`valid`: key and nonce in 1 to
n-1, k·G not the point at infinity, r and s not 0) and the self-check accepts it (`good`). Both are
premises here: no winner for the real curve is proved in this file. -/
theorem Secp.wins_first (hp : Secp.CoprimeP) (cl : Secp.Closed hp) (ha : Secp.Assoc hp) (hs : Secp.VerifyKeySound hp cl ha)
    (a : Inputs) (out : Bytes 65)
    (valid : Secp.attemptValid hp cl ha a.ctx a.sk a.msg (a.nonce 0) out)
    (good : Secp.verifyKeyOk hp cl ha a.sk a.msg (sig64Of65 out) = true) :
    a.Wins (Secp.spec hp cl ha hs) 0 out :=
  Inputs.wins_first (Secp.keyValid a.sk valid.1 valid.2.1) valid good

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
end
