/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.AccessSpan
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.StoppedCalls
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LivePlacement
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.DoubleBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyField

/-! The field contracts use the same linked words even when the point
caller hides its next PC. Reuse the entry windows for the stopped image. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel
open Gen
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open ECDSA.Inner.V
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
variable {E : Env} {P : VA → Prop} {s : State} {p q stop : VA} {a b n m : Nat}

theorem byteStop (stop : VA) (h : ByteBudget E s p n) :
    ByteBudget (stopAt E stop) s p n :=
  ⟨stackStop.mpr h.toStackBudget,h.byte⟩

theorem Mapped.pointRead (h : Mapped P s) (span : SpanAt P p n 8) :
    EC.PointRead s p n := by
  refine ⟨span.low,?_⟩
  intro i fit
  exact h.read (span.subspan (32 * i) fit rfl (by decide) (by omega))

theorem pointWriteStop (stop : VA) (span : SpanAt P p n 8)
    (write : ∀ off size, off + size ≤ n → WriteNormalOK E s (p + BitVec.ofNat 64 off) size) :
    EC.PointWrite (stopAt E stop) s p n := by
  refine ⟨span.low,fun i hi => writeNormalStop.mpr (write (16 * i) 16 hi),?_⟩
  intro i fit
  have sub : SpanAt P (p + BitVec.ofNat 64 (16 * i)) 16 8 :=
    span.subspan (16 * i) fit rfl (by decide) (by omega)
  exact beq_iff_eq.mpr sub.aligned

theorem Apart.disjoint (h : Apart p n q m) (l : SpanAt P p n a) (r : SpanAt P q m b) :
    EC.DisjointRange p n q m := by
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  have left := l.low
  have right := r.low
  have hit := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at hit
  unfold Apart at h
  omega

def fieldTexts : List Listing.Text :=
  [CtFeNorm.listing,CtFeCmov.listing,CtFeIsZero.listing,CtFeAdd.listing,CtFeSub.listing,
    CtFeMul.listing,CtFeSqr.listing,CtFeSqrN.listing,CtFeInv.listing]

variable [Load]

abbrev stoppedFieldBase := Shared.base CtFeNorm.listing

def fieldOutside (stop : VA) (t : Listing.Text) : Bool :=
  decide (stop.toNat < (stoppedFieldBase + t.entry).toNat ∨
    (stoppedFieldBase + t.entry).toNat + 4*t.count ≤ stop.toNat)

abbrev FieldClear (stop : VA) := fieldTexts.all (fieldOutside stop) = true

/-- The field code is away from an address, compared by the distances. -/
theorem fieldClearAt (stop : VA) {k : Nat} [Shared.Offset stop k]
    (h : (decide (k < 2^23) && fieldTexts.all fun t => decide
      (BitVec.ofNat 64 (Shared.locate t) - t.entry = BitVec.ofNat 64 (Shared.locate CtFeNorm.listing) - CtFeNorm.listing.entry ∧
       (k < Shared.locate t ∨ Shared.locate t + 4*t.count ≤ k))) = true) : FieldClear stop := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold FieldClear
  rw [List.all_eq_true] at *
  intro t ht
  have g := of_decide_eq_true (h.2 t ht)
  unfold fieldOutside stoppedFieldBase
  rw [← Shared.baseSame t CtFeNorm.listing (decide_eq_true g.1)]
  refine decide_eq_true ?_
  rw [Shared.origin_nat, Shared.Offset.nat (v := stop) h.1]
  omega

private theorem symbol (code : LinkedCode E) (clear : FieldClear stop)
    (t : Listing.Text) (mem : t ∈ fieldTexts) (listed : t ∈ AllCT1.allListings)
    (same : Shared.base t = stoppedFieldBase) (low : (stoppedFieldBase + t.entry).toNat + 4*t.count ≤ 2^55) :
    ECDSA.Linked.mapped (stopAt E stop) (stoppedFieldBase - fieldUnit) fieldUnit t.entry t.count t.words := by
  have apart : fieldOutside stop t = true := List.all_eq_true.mp clear t mem
  simp only [fieldOutside,decide_eq_true_eq] at apart
  intro i hi
  rw [BitVec.sub_add_cancel]
  have word := code _ _ (Shared.code t listed i hi)
  rw [same] at word
  exact ⟨word,outsideText _ _ _ low apart i hi⟩

private theorem fieldLow (t : Listing.Text) (same : decide (BitVec.ofNat 64 (Shared.locate t) - t.entry =
      BitVec.ofNat 64 (Shared.locate CtFeNorm.listing) - CtFeNorm.listing.entry) = true)
    (size : decide (t.count ≤ 2^20) = true) : (stoppedFieldBase + t.entry).toNat + 4*t.count ≤ 2^55 := by
  unfold stoppedFieldBase
  rw [← Shared.baseSame t CtFeNorm.listing same]
  exact Shared.textLow t size

theorem fieldCallees (good : E.Safe) (det : CodeDet E.code) (code : LinkedCode E)
    (clear : FieldClear stop) (fermat : EC.FermatP) :
    EC.FeCallees (stopAt E stop) (EC.fieldPCs (Shared.base CtFeNorm.listing))
      EC.fieldDepths (EC.fieldPres (stopAt E stop)) := by
  have kit : FieldSymbols (stopAt E stop) (stoppedFieldBase - fieldUnit) := by
    constructor
    · exact symbol code clear CtFeNorm.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeNorm.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeCmov.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeCmov.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeIsZero.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeIsZero.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeAdd.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeAdd.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeSub.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeSub.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeMul.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeMul.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeSqr.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeSqr.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeSqrN.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeSqrN.listing (by decide +kernel) (by decide +kernel))
    · exact symbol code clear CtFeInv.listing (by repeat first | exact .head _ | apply List.Mem.tail)
        (by repeat first | exact .head _ | apply List.Mem.tail) (by by_distance) (fieldLow CtFeInv.listing (by decide +kernel) (by decide +kernel))
  have image := fieldImage (stopAt_safe good stop) kit
  rw [BitVec.sub_add_cancel] at image
  exact image.callees (stopAt_safe good stop) (stopAt_det det stop) fermat

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
