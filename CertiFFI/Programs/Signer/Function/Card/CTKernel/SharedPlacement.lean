/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Load
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedPair
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedBytes
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.LinkedWitness
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Return

/-! Resolve the object-relative listings against the loaded signer. The
generated symbols supply the offsets and proofs for the actual image words.
Check every result of the lookup, including entries at object offset zero. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.CT1Lift
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

structure Placed where
  text : Text
  off : Nat
  proof : ImageSymbol layout image off text.count text.words

def bindSymbol (text : Text) {off : Nat}
    (h : ImageSymbol layout image off text.count text.words) : Placed := ⟨text,off,h⟩

def symbols : List Placed := [
  bindSymbol CtFeCmov.listing Symbols.ctFeCmov,
  bindSymbol CtFeNorm.listing Symbols.ctFeNorm,
  bindSymbol CtFeIsZero.listing Symbols.ctFeIsZero,
  bindSymbol CtFeAdd.listing Symbols.ctFeAdd,
  bindSymbol CtFeSub.listing Symbols.ctFeSub,
  bindSymbol CtFeNeg.listing Symbols.ctFeNeg,
  bindSymbol CtFeMul.listing Symbols.ctFeMul,
  bindSymbol CtFeSqr.listing Symbols.ctFeSqr,
  bindSymbol CtFeSqrN.listing Symbols.ctFeSqrN,
  bindSymbol CtFeInv.listing Symbols.ctFeInv,
  bindSymbol CtFeFromBytes.listing Symbols.ctFeFromBytes,
  bindSymbol CtFeToBytes.listing Symbols.ctFeToBytes,
  bindSymbol CtScCmov.listing Symbols.ctScCmov,
  bindSymbol CtScIsZero.listing Symbols.ctScIsZero,
  bindSymbol CtScIsCanonical.listing Symbols.ctScIsCanonical,
  bindSymbol CtScIsHigh.listing Symbols.ctScIsHigh,
  bindSymbol CtScNeg.listing Symbols.ctScNeg,
  bindSymbol CtScAdd.listing Symbols.ctScAdd,
  bindSymbol CtScMul.listing Symbols.ctScMul,
  bindSymbol CtScSqrN.listing Symbols.ctScSqrN,
  bindSymbol CtScInv.listing Symbols.ctScInv,
  bindSymbol CtScFromBytes.listing Symbols.ctScFromBytes,
  bindSymbol CtScToBytes.listing Symbols.ctScToBytes,
  bindSymbol CtGeCmov.listing Symbols.ctGeCmov,
  bindSymbol CtGejCmov.listing Symbols.ctGejCmov,
  bindSymbol CtTableSelect.listing Symbols.ctTableSelect,
  bindSymbol CtGejDouble.listing Symbols.ctGejDouble,
  bindSymbol CtGejAddGe.listing Symbols.ctGejAddGe,
  bindSymbol CtGejAdd.listing Symbols.ctGejAdd,
  bindSymbol CtEcmultGen.listing Symbols.ctEcmultGen,
  bindSymbol CtEcmult.listing Symbols.ctEcmult,
  bindSymbol CtGejToAffine.listing Symbols.ctGejToAffine,
  bindSymbol CtSha256Compress.listing Symbols.ctSha256Compress,
  bindSymbol CtHmacSha256.listing Symbols.ctHmacSha256,
  bindSymbol CtRfc6979Init.listing Symbols.ctRfc6979Init,
  bindSymbol CtRfc6979Next.listing Symbols.ctRfc6979Next,
  bindSymbol CtEcdsaAttempt.listing Symbols.ctEcdsaAttempt,
  bindSymbol CtEcdsaVerifyKey.listing Symbols.ctEcdsaVerifyKey,
  bindSymbol CtEcdsaSignInner.listing Symbols.ctEcdsaSignInner,
  bindSymbol CtEcdsaSignEnvelope.listing Symbols.ctEcdsaSignEnvelope]

theorem complete : symbols.map Placed.text = AllCT1.allListings := rfl

def locate (t : Text) : Nat :=
  ((symbols.find? fun row => row.text.entry == t.entry && row.text.count == t.count).map
    Placed.off).getD 0

private theorem offsets : symbols.all (fun row => locate row.text == row.off) = true := by
  decide +kernel

section
variable [Load]

/-- Where a listing starts when the program is loaded at the address of `Load`. -/
def base (t : Text) : BitVec 64 :=
  Load.textAt + BitVec.ofNat 64 (locate t) - t.entry

theorem located (row : Placed) (h : row ∈ symbols) :
    base row.text + row.text.entry = Load.textAt + BitVec.ofNat 64 row.off := by
  have eq : locate row.text = row.off := eq_of_beq (List.all_eq_true.mp offsets row h)
  unfold base
  rw [eq, BitVec.sub_add_cancel]

/-- A word of a listing, as a distance from the start of the code. -/
theorem site (t : Text) (k : Nat) :
    base t + t.entry + BitVec.ofNat 64 k = Load.textAt + BitVec.ofNat 64 (locate t + k) := by
  unfold base
  rw [BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem siteLow (t : Text) (k : Nat) (h : decide (locate t + k < 2^23) = true) :
    (base t + t.entry + BitVec.ofNat 64 k).toNat < 2^55 := by
  rw [site]
  exact Load.low55 (of_decide_eq_true h)

theorem siteTarget (t u : Text) (k j : Nat) (imm : BitVec 26)
    (h : decide (CertiFFI.Card.Walk.Table.destination (BitVec.ofNat 64 (locate t + k)) imm =
      BitVec.ofNat 64 (locate u + j)) = true) :
    CertiFFI.Card.Walk.Table.destination (base t + t.entry + BitVec.ofNat 64 k) imm =
      base u + u.entry + BitVec.ofNat 64 j := by
  rw [site, site]
  exact Load.destination (of_decide_eq_true h)

theorem code (t : Text) (h : t ∈ AllCT1.allListings) (i : Nat) (hi : i < t.count) :
    (imageEnv Load.layout args image).code
      (base t + t.entry + BitVec.ofNat 64 (4 * i)) (t.words i) := by
  rw [← complete] at h
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
  exact (Load.symbol row.proof).code (located row mem) i hi

end

attribute [local instance] Load.signed

def deployment : EntryCT2.Layout := ⟨args,base,pa⟩

theorem imageCode {pc : BitVec 64} {w : BitVec 32} (h : (pc,w) ∈ deployment.image) :
    (imageEnv layout args image).code pc w := by
  obtain ⟨t,ht,word⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,hi,eq⟩ := mem_textImagePairs word
  have e := Prod.mk.inj eq
  rw [e.1,e.2]
  change (imageEnv layout args image).code
    (base b + b.entry + BitVec.ofInt 64 (4 * (i : Int))) (b.words i)
  rw [show BitVec.ofInt 64 (4 * (i : Int)) = BitVec.ofNat 64 (4 * i) by
    rw [show (4 : Int) * i = ((4 * i : Nat) : Int) by omega, BitVec.ofInt_natCast]]
  exact code b hb i hi

open CertiFFI.Grades
open IsaWitness.Std.Translate

theorem wordAt (j : Fin 2) {pc : BitVec 64} {w : BitVec 32}
    (h : lookupWord deployment.image pc = some w) :
    pc ≠ args.ret ∧ el0FetchPA? (state j) pc = some (pa pc) ∧
      readWord32 (state j).mem (pa pc) = some w := by
  obtain ⟨_, off, fit, _, rfl, rfl⟩ := imageCode (lookupWord_mem h)
  have scope : ctCodeScope layout (layout.textBase + BitVec.ofNat 64 off) :=
    ⟨off, by omega, rfl⟩
  exact ⟨fun eq => (x j).system.disjoint.ret_out (eq ▸ scope),
    execPA j scope, codeBytes j off fit⟩

theorem classified : CT1KernelCert deployment.listings := deployment.classified

theorem entry (i : Fin 2) : deployment.Entry (state i) := by
  refine EntryCT2.entry_of_sign (x i) ?_ (sb i) (fun _ h => writePA i h)
  decide +kernel

theorem envelopeResume :
    base CtEcdsaSignEnvelope.listing + CtEcdsaSignEnvelope.entry + 32#64 ≠ args.ret := by
  decide +kernel

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
