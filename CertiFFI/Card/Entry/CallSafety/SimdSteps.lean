/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdLift
public import CertiFFI.Card.Entry.CallSafety.SimdGrants
public import CertiFFI.Card.Walk.OpStepVectorPlain
public import CertiFFI.Card.Walk.OpStepVectorLoadPair
public import CertiFFI.Card.Walk.OpStepVectorStorePair

/-! One recorded step for each of the six loads and stores of vector registers that `listing` names. `paths` writes one use of these
theorems for each such instruction. `off` is the offset in bytes, as a plain number. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export CycleKeepsUser
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorPairSize)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {nextW : BitVec 32} {s : State}

/-- What the kernel computes about the word of one instruction. -/
def wordOk (op : Listing.Op) : Bool :=
  wordContinuesOk op.encode && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode && IsaWitness.Std.Simd.checkControls op.encode

/-- One load or store: where it is, and what comes after it. -/
structure Site (plan : AccessPlan) (E : Env) (pc next : VA) (op : Listing.Op) : Prop where
  good : E.Safe
  det : CodeDet E.code
  placed : plan pc = some (op, 1)
  code : E.code pc op.encode
  after : ∃ w, E.code next w
  step : pc + 4#64 = next
  ok : wordOk op = true

namespace Site
variable {op : Listing.Op}
theorem word (h : Site plan E pc next op) :
    Continues op.encode ∧ IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true ∧ IsaWitness.Std.Simd.KeepsControls op.encode := by
  have ok := h.ok
  unfold wordOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  exact ⟨continues_of_ok ok.1.1, ok.1.2, IsaWitness.Std.Simd.keeps_of_check ok.2⟩
end Site

theorem ldrU (f : SimdFpUnsigned.Ldr.Fields) (h : Site plan E pc next (.vec (.ldrU f)))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : SimdFpUnsigned.offset sz f.imm = off) (cf : classifyForm (Listing.Op.vec (.ldrU f)).encode = some SimdFpUnsigned.Ldr.form)
    (sh : shape (.vec (.ldrU f)) = .memory ⟨f.rn, off, sz.bytes, false, none⟩) (stack : stackOK x.core.sp f.rn) (d : BitVec (sz.bytes * 8))
    (span : SpanAt scope (Simd.address x f.rn + off) sz.bytes 1) (perm : ReadOK s x.core.V (Simd.address x f.rn + off) sz.bytes d) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rt d)) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span ⟨rfl, d, perm⟩
    (Simd.stepLdrVU h.good h.det h.code after c n h.step k x f cf rfl sz size stack d perm)

theorem ldur (f : SimdFpImmediate.Ldur.Fields) (h : Site plan E pc next (.vec (.ldur f)))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : sign_extend f.imm 64 = off) (cf : classifyForm (Listing.Op.vec (.ldur f)).encode = some SimdFpImmediate.Ldur.form)
    (sh : shape (.vec (.ldur f)) = .memory ⟨f.rn, off, sz.bytes, false, none⟩) (stack : stackOK x.core.sp f.rn) (d : BitVec (sz.bytes * 8))
    (span : SpanAt scope (Simd.address x f.rn + off) sz.bytes 1) (perm : ReadOK s x.core.V (Simd.address x f.rn + off) sz.bytes d) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rt d)) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span ⟨rfl, d, perm⟩
    (Simd.stepLdurV h.good h.det h.code after c n h.step k x f cf rfl sz size stack d perm)

theorem strU (f : SimdFpUnsigned.Str.Fields) (h : Site plan E pc next (.vec (.strU f)))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : SimdFpUnsigned.offset sz f.imm = off) (cf : classifyForm (Listing.Op.vec (.strU f)).encode = some SimdFpUnsigned.Str.form)
    (sh : shape (.vec (.strU f)) = .memory ⟨f.rn, off, sz.bytes, true, none⟩) (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn + off) sz.bytes 1) (perm : WriteNormalOK E s (Simd.address x f.rn + off) sz.bytes) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withStore x sz f.rt (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span perm
    (Simd.stepStrVU h.good h.det h.code after c n h.step k x f cf rfl sz size stack perm)

theorem stur (f : SimdFpImmediate.Stur.Fields) (h : Site plan E pc next (.vec (.stur f)))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : sign_extend f.imm 64 = off) (cf : classifyForm (Listing.Op.vec (.stur f)).encode = some SimdFpImmediate.Stur.form)
    (sh : shape (.vec (.stur f)) = .memory ⟨f.rn, off, sz.bytes, true, none⟩) (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn + off) sz.bytes 1) (perm : WriteNormalOK E s (Simd.address x f.rn + off) sz.bytes) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withStore x sz f.rt (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span perm
    (Simd.stepSturV h.good h.det h.code after c n h.step k x f cf rfl sz size stack perm)

/-- `d` goes into the first register, `e` into the second. -/
theorem ldpV (f : SimdFpPair.LdpOffset.Fields) (h : Site plan E pc next (.ldpV f))
    (x : Simd.Snap) {sz : VectorPairSize} {off : VA} (size : SimdFpPair.pairSize f.opc = some sz) (two : SimdFpPair.duplicates f.rt f.rt2 = false)
    (offset : SimdFpPair.pairOffset sz f.imm = off) (cf : classifyForm (Listing.Op.ldpV f).encode = some SimdFpPair.LdpOffset.form)
    (sh : shape (.ldpV f) = .memory ⟨f.rn, off, sz.transfer.bytes + sz.transfer.bytes, false, none⟩) (stack : stackOK x.core.sp f.rn)
    (d e : BitVec (sz.transfer.bytes * 8))
    (span : SpanAt scope (Simd.address x f.rn + off) (sz.transfer.bytes + sz.transfer.bytes) 1)
    (first : ReadOK s x.core.V (Simd.address x f.rn + off) sz.transfer.bytes d)
    (second : ReadOK s x.core.V (Simd.address x f.rn + off + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes e) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad (Simd.withLoad x f.rt d) f.rt2 e)) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span ⟨rfl, _, SimdAccess.readAppend first second⟩
    (Simd.stepLdpV h.good h.det h.code after c n h.step k x f cf rfl sz size two stack d e first second)

/-- The first register goes to the lower address. -/
theorem stpV (f : SimdFpPair.StpOffset.Fields) (h : Site plan E pc next (.stpV f))
    (x : Simd.Snap) {sz : VectorPairSize} {off : VA} (size : SimdFpPair.pairSize f.opc = some sz)
    (offset : SimdFpPair.pairOffset sz f.imm = off) (cf : classifyForm (Listing.Op.stpV f).encode = some SimdFpPair.StpOffset.form)
    (sh : shape (.stpV f) = .memory ⟨f.rn, off, sz.transfer.bytes + sz.transfer.bytes, true, none⟩) (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn + off) (sz.transfer.bytes + sz.transfer.bytes) 1)
    (perm : Access.WriteGrant E s (Simd.address x f.rn + off) (sz.transfer.bytes + sz.transfer.bytes)) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withStore (Simd.withStore x sz.transfer f.rt (Simd.address x f.rn + off)) sz.transfer f.rt2
        (Simd.address x f.rn + off + BitVec.ofNat 64 sz.transfer.bytes))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  obtain ⟨first, second⟩ := SimdAccess.pairWrite span perm
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span perm.writeNormalOK
    (Simd.stepStpVAny h.good h.det h.code after c n h.step k x f cf rfl sz size stack first second)

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
