/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunEntryReplayedMemory
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
public import CertiFFI.Card.Entry.CallSafety.RetryPlan
/-! Loads and stores, also pairs and those that advance the pointer: each may be cut off and started again, for any operands. Proved once here,
so no program needs a retry proof of its own. `CallSafety.RetryLookup` collects them. -/
open IsaWitness.Release.Export.Entry.Replayed (e1 e2 e4 half n1 n4)
open IsaWitness.Release.Export.Interrupt.Entry (alignedStack)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Replayed
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open CertiFFI.Card.Walk CertiFFI.Card.Entry
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms OSWitness.Machine
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases bumps)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

open IsaWitness.Forms.Impl.Forms.LoadStore IsaWitness.Forms.Impl.LdstKit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open CertiFFI.Card.Rules.Release.Export.LineCert
variable {P : VA → Prop} {p : RunStep} {v a : VA} {n al : Nat}

theorem SpanDvd (s : SpanAt P v n al) (h : n ∣ al) : SpanAt P v n n :=
  ⟨s.low, by rw [← Nat.mod_mod_of_dvd _ h, s.aligned, Nat.zero_mod], s.covers⟩
theorem size32 (c : Prop) [Decidable c] : ScalarSize (dbytes (if c then 64 else 32)) := by
  split <;> (unfold ScalarSize; decide +kernel)
/-- A single load. Words and doublewords may lie at any alignment, halfwords need 2. -/
theorem loadOne {k : Nat} (e : n = k) (size : ScalarSize n) (span : SpanAt P v k al) (half : n = 2 → 2 ∣ al) (clean : CleanSpan p v k) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.read a n d) := by
  subst e
  rcases size with rfl | rfl | rfl | rfl
  · exact readAt (SpanDvd span (Nat.one_dvd _)) clean (.inl rfl) eq
  · exact readAt (SpanDvd span (half rfl)) clean (.inr (.inl rfl)) eq
  · exact readWordAt span clean eq
  · exact readDoubleAt span clean eq
theorem storeOne {k : Nat} (e : n = k) (size : ScalarSize n) (span : SpanAt P v k al) (div : n ∣ al) (eq : a = v) (value : BitVec (n * 8)) :
    Allowed P p .MemOp_STORE (fun d => Mem.Call.write a n d value) := by
  subst e; exact writeAt (SpanDvd span div) size eq value
theorem loadTwo {dsz : Nat} (w : dsz = 64 ∨ dsz = 32) (span : SpanAt P v (2 * dbytes dsz) al) (div : dbytes dsz = 4 → 4 ∣ al)
    (clean : CleanSpan p v (2 * dbytes dsz)) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.readP a (pbytes2 dsz) d true) := by
  rcases w with rfl | rfl
  · exact readWideAt span clean eq
  · exact readPairWAt span (div rfl) clean eq
theorem s1 : ScalarSize (dbytes 8) := .inl rfl
theorem s2 : ScalarSize (dbytes 16) := .inr (.inl rfl)
theorem s4 : ScalarSize (dbytes 32) := .inr (.inr (.inl rfl))
theorem storeTwoAt {dsz : Nat} (w : dsz = 64 ∨ dsz = 32) (span : SpanAt P v (2 * dbytes dsz) al) (div : dbytes dsz ∣ al) (eq : a = v)
    (value : BitVec (pbytes2 dsz * 8)) : Allowed P p .MemOp_STORE (fun d => Mem.Call.writeP a (pbytes2 dsz) d true value) := by
  rcases w with rfl | rfl
  · have q : (8 : Nat) ∣ al := div
    exact writePairAt ⟨span.low, by rw [← Nat.mod_mod_of_dvd _ q, span.aligned, Nat.zero_mod], span.covers⟩ eq value
  · exact writePairLaneAt span div eq value
theorem width (c : Prop) [Decidable c] : (if c then 64 else 32) = 64 ∨ (if c then 64 else 32) = 32 := by split <;> simp

theorem baseEq {m a₀ : State} {Rel Stop R okCall} (h : SiteInputs P p m a₀ Rel Stop R @okCall) (see : Int) (n : BitVec 5) :
    baseVal n (Register.SEE.set see m.regs) = OpStep.baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 n := by
  rw [← h.gpr, ← h.sp]; rfl

macro "one_case" : tactic => `(tactic| (
  intro c hc
  cases hc with
  | head => exact ⟨false, rfl⟩
  | tail _ hc => cases hc with
    | head => exact ⟨true, rfl⟩
    | tail _ hc => cases hc))
theorem ldrU (x : LdrImmU.Fields) {d : Nat} : Replayable (.ldrU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite LdrImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := LdrImmU.execSpec) rfl (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.load
  case mem => intro r e; subst r; exact loadOne rfl (size32 _) span (half _) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strU (x : StrImmU.Fields) {d : Nat} (al : dbytes (StrImmU.dsz x) ∣ d) : Replayable (.strU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite StrImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := StrImmU.execSpec) rfl (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.store
  case mem => intro r e; subst r; exact storeOne rfl (size32 _) span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrbU (x : LdrbImmU.Fields) {d : Nat} : Replayable (.ldrbU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite LdrbImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := LdrbImmU.execSpec) rfl (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.load
  case mem => intro r e; subst r; exact loadOne e1 s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strbU (x : StrbImmU.Fields) {d : Nat} (al : dbytes (StrbImmU.dsz x) ∣ d) : Replayable (.strbU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite StrbImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := StrbImmU.execSpec) rfl (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.store
  case mem => intro r e; subst r; exact storeOne e1 s1 span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrhU (x : LdrhImmU.Fields) {d : Nat} (al : 2 ∣ d) : Replayable (.ldrhU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite LdrhImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := LdrhImmU.execSpec) rfl (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.load
  case mem => intro r e; subst r; exact loadOne e2 s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strhU (x : StrhImmU.Fields) {d : Nat} (al : dbytes (StrhImmU.dsz x) ∣ d) : Replayable (.strhU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite StrhImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := StrhImmU.execSpec) rfl (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.store
  case mem => intro r e; subst r; exact storeOne e2 s2 span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrsbU (x : LdrsbImmU.Fields) {d : Nat} : Replayable (.ldrsbU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite LdrsbImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := LdrsbImmU.execSpec) rfl (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.load
  case mem => intro r e; subst r; exact loadOne rfl s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrshU (x : LdrshImmU.Fields) {d : Nat} (al : 2 ∣ d) : Replayable (.ldrshU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite LdrshImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := LdrshImmU.execSpec) rfl (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.load
  case mem => intro r e; subst r; exact loadOne rfl s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrswU (x : LdrswImmU.Fields) {d : Nat} : Replayable (.ldrswU x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSite LdrswImmU.data x loadLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (E := LdrswImmU.execSpec) rfl (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.load
  case mem => intro r e; subst r; exact loadOne rfl s4 span n4 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldur (x : Ldur.Fields) {d : Nat} : Replayable (.ldur x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Ldur.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4616, 4617, 4618]) (q := loadProg 4614 4615 (Ldur.dsz x) (Ldur.regsz x) false x.Rn x.Rt (Ldur.offset x) false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readOffset
  case mem => intro r e; subst r; exact loadOne rfl (size32 _) span (half _) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem stur (x : Stur.Fields) {d : Nat} (al : dbytes (Stur.dsz x) ∣ d) : Replayable (.stur x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Stur.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4637, 4638, 4639]) (q := storeProg 4614 4615 (Stur.dsz x) x.Rn x.Rt (Stur.offset x) false false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writeOffset
  case mem => intro r e; subst r; exact storeOne rfl (size32 _) span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem sturb (x : Sturb.Fields) {d : Nat} (al : dbytes (Sturb.dsz x) ∣ d) : Replayable (.sturb x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Sturb.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4640, 4641, 4642]) (q := storeProg 4614 4615 (Sturb.dsz x) x.Rn x.Rt (Sturb.offset x) false false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writeOffset
  case mem => intro r e; subst r; exact storeOne rfl s1 span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldursb (x : Ldursb.Fields) {d : Nat} : Replayable (.ldursb x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Ldursb.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4625, 4626, 4627]) (q := loadProg 4614 4615 (Ldursb.dsz x) (Ldursb.regsz x) true x.Rn x.Rt (Ldursb.offset x) false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readOffset
  case mem => intro r e; subst r; exact loadOne rfl s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldursh (x : Ldursh.Fields) {d : Nat} (al : 2 ∣ d) : Replayable (.ldursh x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Ldursh.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4628, 4629, 4630]) (q := loadProg 4614 4615 (Ldursh.dsz x) (Ldursh.regsz x) true x.Rn x.Rt (Ldursh.offset x) false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readOffset
  case mem => intro r e; subst r; exact loadOne rfl s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldursw (x : Ldursw.Fields) {d : Nat} : Replayable (.ldursw x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Ldursw.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4631, 4632, 4633]) (q := loadProg 4614 4615 (Ldursw.dsz x) (Ldursw.regsz x) true x.Rn x.Rt (Ldursw.offset x) false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readOffset
  case mem => intro r e; subst r; exact loadOne rfl s4 span n4 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrPost (x : LdrImmPost.Fields) {d : Nat} (ov : LdrImmPost.overlap x = false) : Replayable (.ldrPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4465, 4466, 4467]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrImmPost.dsz x) (LdrImmPost.regsz x) false x.Rn x.Rt (LdrImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrImmPost.D false x) = _; unfold LdrImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrImmPost.D true x) = _; unfold LdrImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPost
  case mem => intro r e; subst r; exact loadOne rfl (size32 _) span (half _) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrbPost (x : LdrbImmPost.Fields) {d : Nat} (ov : LdrbImmPost.overlap x = false) : Replayable (.ldrbPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrbImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4474, 4475, 4476]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrbImmPost.dsz x) (LdrbImmPost.regsz x) false x.Rn x.Rt (LdrbImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbImmPost.D false x) = _; unfold LdrbImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbImmPost.D true x) = _; unfold LdrbImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPost
  case mem => intro r e; subst r; exact loadOne e1 s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrhPost (x : LdrhImmPost.Fields) {d : Nat} (al : 2 ∣ d) (ov : LdrhImmPost.overlap x = false) : Replayable (.ldrhPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrhImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4483, 4484, 4485]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrhImmPost.dsz x) (LdrhImmPost.regsz x) false x.Rn x.Rt (LdrhImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrhImmPost.D false x) = _; unfold LdrhImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrhImmPost.D true x) = _; unfold LdrhImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPost
  case mem => intro r e; subst r; exact loadOne e2 s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrsbPost (x : LdrsbImmPost.Fields) {d : Nat} (ov : LdrsbImmPost.overlap x = false) : Replayable (.ldrsbPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrsbImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4492, 4493, 4494]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrsbImmPost.dsz x) (LdrsbImmPost.regsz x) true x.Rn x.Rt (LdrsbImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrsbImmPost.D false x) = _; unfold LdrsbImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrsbImmPost.D true x) = _; unfold LdrsbImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPost
  case mem => intro r e; subst r; exact loadOne e1 s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrshPost (x : LdrshImmPost.Fields) {d : Nat} (al : 2 ∣ d) (ov : LdrshImmPost.overlap x = false) : Replayable (.ldrshPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrshImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4501, 4502, 4503]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrshImmPost.dsz x) (LdrshImmPost.regsz x) true x.Rn x.Rt (LdrshImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrshImmPost.D false x) = _; unfold LdrshImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrshImmPost.D true x) = _; unfold LdrshImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPost
  case mem => intro r e; subst r; exact loadOne e2 s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrswPost (x : LdrswImmPost.Fields) {d : Nat} (ov : LdrswImmPost.overlap x = false) : Replayable (.ldrswPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrswImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4510, 4511, 4512]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrswImmPost.dsz x) (LdrswImmPost.regsz x) true x.Rn x.Rt (LdrswImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrswImmPost.D false x) = _; unfold LdrswImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrswImmPost.D true x) = _; unfold LdrswImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPost
  case mem => intro r e; subst r; exact loadOne e4 s4 span n4 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strPost (x : StrImmPost.Fields) {d : Nat} (al : dbytes (StrImmPost.dsz x) ∣ d) (ov : StrImmPost.overlap x = false) : Replayable (.strPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4519, 4520, 4521]) (q := IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 (StrImmPost.dsz x) x.Rn x.Rt (StrImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrImmPost.D false x) = _; unfold StrImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrImmPost.D true x) = _; unfold StrImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writePost
  case mem => intro r e; subst r; exact storeOne rfl (size32 _) span al (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strbPost (x : StrbImmPost.Fields) {d : Nat} (al : dbytes (StrbImmPost.dsz x) ∣ d) (ov : StrbImmPost.overlap x = false) : Replayable (.strbPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrbImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4528, 4529, 4530]) (q := IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 (StrbImmPost.dsz x) x.Rn x.Rt (StrbImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbImmPost.D false x) = _; unfold StrbImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbImmPost.D true x) = _; unfold StrbImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writePost
  case mem => intro r e; subst r; exact storeOne e1 s1 span al (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strPre (x : StrImmPre.Fields) {d : Nat} (al : dbytes (StrImmPre.dsz x) ∣ d) (ov : StrImmPre.overlap x = false) : Replayable (.strPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrImmPre.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4522, 4523, 4524]) (q := IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 (StrImmPre.dsz x) x.Rn x.Rt (StrImmPre.offset x) false true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrImmPre.D false x) = _; unfold StrImmPre.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrImmPre.D true x) = _; unfold StrImmPre.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writePre
  case mem => intro r e; subst r; exact storeOne rfl (size32 _) span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrReg (x : LdrReg.Fields) {d : Nat} (ov : x.opt.getLsbD 1 = true) : Replayable (.ldrReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4548, 4549, 4550]) (q := loadSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (LdrReg.shiftOf x)) (LdrReg.dsz x) (LdrReg.regsz x) false x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrReg.D false x) = _; unfold LdrReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrReg.D true x) = _; unfold LdrReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.indexed
  case mem => intro r e s f; subst r; subst s; exact loadOne rfl (size32 _) span (half _) (show Access.Read _ _ _ from valid.permission).clean (indexedAddress h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrhReg (x : LdrhReg.Fields) {d : Nat} (al : 2 ∣ d) (ov : x.opt.getLsbD 1 = true) : Replayable (.ldrhReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrhReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4554, 4555, 4556]) (q := loadSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (LdrhReg.shiftOf x)) (LdrhReg.dsz x) (LdrhReg.regsz x) false x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrhReg.D false x) = _; unfold LdrhReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrhReg.D true x) = _; unfold LdrhReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.indexed
  case mem => intro r e s f; subst r; subst s; exact loadOne rfl s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (indexedAddress h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrsbReg (x : LdrsbReg.Fields) {d : Nat} (ov : x.opt.getLsbD 1 = true) : Replayable (.ldrsbReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrsbReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4557, 4558, 4559]) (q := loadSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (LdrsbReg.shiftOf x)) (LdrsbReg.dsz x) (LdrsbReg.regsz x) true x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrsbReg.D false x) = _; unfold LdrsbReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrsbReg.D true x) = _; unfold LdrsbReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.indexed
  case mem => intro r e s f; subst r; subst s; exact loadOne rfl s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (indexedAddress h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrshReg (x : LdrshReg.Fields) {d : Nat} (al : 2 ∣ d) (ov : x.opt.getLsbD 1 = true) : Replayable (.ldrshReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrshReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4560, 4561, 4562]) (q := loadSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (LdrshReg.shiftOf x)) (LdrshReg.dsz x) (LdrshReg.regsz x) true x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrshReg.D false x) = _; unfold LdrshReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrshReg.D true x) = _; unfold LdrshReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.indexed
  case mem => intro r e s f; subst r; subst s; exact loadOne rfl s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (indexedAddress h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrswReg (x : LdrswReg.Fields) {d : Nat} (ov : x.opt.getLsbD 1 = true) : Replayable (.ldrswReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrswReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4563, 4564, 4565]) (q := loadSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (LdrswReg.shiftOf x)) (LdrswReg.dsz x) (LdrswReg.regsz x) true x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrswReg.D false x) = _; unfold LdrswReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrswReg.D true x) = _; unfold LdrswReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.indexed
  case mem => intro r e s f; subst r; subst s; exact loadOne rfl s4 span n4 (show Access.Read _ _ _ from valid.permission).clean (indexedAddress h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strReg (x : StrReg.Fields) {d : Nat} (al : dbytes (StrReg.dsz x) ∣ d) (ov : x.opt.getLsbD 1 = true) : Replayable (.strReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4569, 4570, 4571]) (q := storeSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (StrReg.shiftOf x)) (StrReg.dsz x) x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrReg.D false x) = _; unfold StrReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrReg.D true x) = _; unfold StrReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writeIndexed
  case mem => intro r e s f; subst r; subst s; exact storeOne rfl (size32 _) span al (indexedAddress h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strhReg (x : StrhReg.Fields) {d : Nat} (al : dbytes (StrhReg.dsz x) ∣ d) (ov : x.opt.getLsbD 1 = true) : Replayable (.strhReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrhReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4575, 4576, 4577]) (q := storeSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (StrhReg.shiftOf x)) (StrhReg.dsz x) x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrhReg.D false x) = _; unfold StrhReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrhReg.D true x) = _; unfold StrhReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writeIndexed
  case mem => intro r e s f; subst r; subst s; exact storeOne rfl s2 span al (indexedAddress h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrbReg (x : LdrbReg.Fields) {d : Nat} : Replayable (.ldrbReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have acc : match indexedByte x.Rn x.Rm x.Rt x.opt x.S false with
    | .unsupported => False
    | .noData => True
    | .memory q => q.Valid E P p d := rec.access
  unfold indexedByte at acc
  by_cases conds : x.opt = 3#3 ∧ x.S = 0#1 ∧ x.Rn.toNat ≠ 31 ∧ x.Rm.toNat < 31 ∧ x.Rt.toNat ≠ 31
  case neg =>
    rw [ite_eq_right conds] at acc
    by_cases wide : x.opt.getLsbD 1 = true ∧ x.Rn.toNat ≠ 31 ∧ x.Rm.toNat < 31 ∧ (x.Rt.toNat ≠ 31 ∨ false = true)
    case neg => rw [ite_eq_right wide] at acc; exact acc.elim
    rw [ite_eq_left wide] at acc
    have ov := wide.1
    have valid := (show Access.Valid E P p _ d from acc)
    have span := valid.span
    refine accessSingle LdrbReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
      h.kit h.ref h.act (by decide +kernel) (ks := [4551, 4552, 4553]) (q := loadSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (LdrbReg.shiftOf x)) (LdrbReg.dsz x) (LdrbReg.regsz x) false x.Rn x.Rt) (by
        intro c hc
        cases hc with
        | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbReg.D false x) = _; unfold LdrbReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc with
          | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbReg.D true x) = _; unfold LdrbReg.D; rw [ov]; rfl⟩
          | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
    apply AccessProgram.indexed
    case mem => intro r e s f; subst r; subst s; exact loadOne e1 s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [show LdrbReg.shiftOf x = 0 from (show LdrbReg.shiftOf x = if x.S = 1#1 then 0 else 0 from rfl).trans (ite_self 0)]; exact indexedAddress h.gpr h.sp)
    case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
  rw [ite_eq_left conds] at acc
  obtain ⟨hopt, hS, _⟩ := conds
  have ov : x.opt.getLsbD 1 = true := by rw [hopt]; decide
  have valid := (show Access.Valid E P p _ d from acc)
  have span := valid.span
  refine accessSingle LdrbReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4551, 4552, 4553]) (q := loadSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (LdrbReg.shiftOf x)) (LdrbReg.dsz x) (LdrbReg.regsz x) false x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbReg.D false x) = _; unfold LdrbReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbReg.D true x) = _; unfold LdrbReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.indexed
  case mem => intro r e s f; subst r; subst s; exact loadOne e1 s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [hopt, show LdrbReg.shiftOf x = 0 from (show LdrbReg.shiftOf x = if x.S = 1#1 then 0 else 0 from rfl).trans (ite_self 0)]; exact indexedAddressPlain h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strbReg (x : StrbReg.Fields) {d : Nat} (al : dbytes (StrbReg.dsz x) ∣ d) : Replayable (.strbReg x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have acc : match indexedByte x.Rn x.Rm x.Rt x.opt x.S true with
    | .unsupported => False
    | .noData => True
    | .memory q => q.Valid E P p d := rec.access
  unfold indexedByte at acc
  by_cases conds : x.opt = 3#3 ∧ x.S = 0#1 ∧ x.Rn.toNat ≠ 31 ∧ x.Rm.toNat < 31 ∧ x.Rt.toNat ≠ 31
  case neg =>
    rw [ite_eq_right conds] at acc
    by_cases wide : x.opt.getLsbD 1 = true ∧ x.Rn.toNat ≠ 31 ∧ x.Rm.toNat < 31 ∧ (x.Rt.toNat ≠ 31 ∨ true = true)
    case neg => rw [ite_eq_right wide] at acc; exact acc.elim
    rw [ite_eq_left wide] at acc
    have ov := wide.1
    have valid := (show Access.Valid E P p _ d from acc)
    have span := valid.span
    refine accessSingle StrbReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
      h.kit h.ref h.act (by decide +kernel) (ks := [4572, 4573, 4574]) (q := storeSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (StrbReg.shiftOf x)) (StrbReg.dsz x) x.Rn x.Rt) (by
        intro c hc
        cases hc with
        | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbReg.D false x) = _; unfold StrbReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc with
          | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbReg.D true x) = _; unfold StrbReg.D; rw [ov]; rfl⟩
          | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
    apply AccessProgram.writeIndexed
    case mem => intro r e s f; subst r; subst s; exact storeOne e1 s1 span al (by rw [show StrbReg.shiftOf x = 0 from (show StrbReg.shiftOf x = if x.S = 1#1 then 0 else 0 from rfl).trans (ite_self 0)]; exact indexedAddress h.gpr h.sp)
    case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
  rw [ite_eq_left conds] at acc
  obtain ⟨hopt, hS, _⟩ := conds
  have ov : x.opt.getLsbD 1 = true := by rw [hopt]; decide
  have valid := (show Access.Valid E P p _ d from acc)
  have span := valid.span
  refine accessSingle StrbReg.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4572, 4573, 4574]) (q := storeSingleProg (.reg x.Rm (AddSubExtend.kind x.opt) (StrbReg.shiftOf x)) (StrbReg.dsz x) x.Rn x.Rt) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbReg.D false x) = _; unfold StrbReg.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbReg.D true x) = _; unfold StrbReg.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writeIndexed
  case mem => intro r e s f; subst r; subst s; exact storeOne e1 s1 span al (by rw [hopt, show StrbReg.shiftOf x = 0 from (show StrbReg.shiftOf x = if x.S = 1#1 then 0 else 0 from rfl).trans (ite_self 0)]; exact indexedAddressPlain h.gpr h.sp)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldp (x : LdpOffset.Fields) {d : Nat} (al : dbytes (LdpOffset.dsz x) = 4 → 4 ∣ d) (o0 : LdpOffset.ovLDP x = false) : Replayable (.ldp x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdpOffset.data x pairLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := []) (q := pairLoadProg (LdpOffset.dsz x) false x.Rn x.Rt x.Rt2 (LdpOffset.offset x) false false false false (LdpOffset.tc x)) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdpOffset.D false x) = _; unfold LdpOffset.D; rw [o0]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdpOffset.D true x) = _; unfold LdpOffset.D; rw [o0]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.loadPair
  case lse => intro r e; subst r; exact h.lse
  case mem => intro r e; subst r; exact loadTwo (width _) span al (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldpPost (x : LdpPost.Fields) {d : Nat} (al : dbytes (LdpPost.dsz x) = 4 → 4 ∣ d) (o0 : LdpPost.ovWB x = false) (o1 : LdpPost.ovLDP x = false) : Replayable (.ldpPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdpPost.data x pairLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := []) (q := pairLoadProg (LdpPost.dsz x) false x.Rn x.Rt x.Rt2 (LdpPost.offset x) true true false false (LdpPost.tc x)) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdpPost.D false x) = _; unfold LdpPost.D; rw [o0, o1]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdpPost.D true x) = _; unfold LdpPost.D; rw [o0, o1]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.loadPair
  case lse => intro r e; subst r; exact h.lse
  case mem => intro r e; subst r; exact loadTwo (width _) span al (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem stp (x : StpOffset.Fields) {d : Nat} (al : dbytes (StpOffset.dsz x) ∣ d) : Replayable (.stp x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StpOffset.data x pairLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := []) (q := pairStoreProg (StpOffset.dsz x) x.Rn x.Rt x.Rt2 (StpOffset.offset x) false false false false (StpOffset.tc x)) (by one_case) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.storePair
  case lse => intro r e; subst r; exact h.lse
  case mem => intro r e; subst r; exact storeTwoAt (width _) span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem stpPre (x : StpPre.Fields) {d : Nat} (al : dbytes (StpPre.dsz x) ∣ d) (o0 : StpPre.ovST x = false) : Replayable (.stpPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StpPre.data x pairLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := []) (q := pairStoreProg (StpPre.dsz x) x.Rn x.Rt x.Rt2 (StpPre.offset x) false true false false (StpPre.tc x)) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StpPre.D false x) = _; unfold StpPre.D; rw [o0]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StpPre.D true x) = _; unfold StpPre.D; rw [o0]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.storePair
  case lse => intro r e; subst r; exact h.lse
  case mem => intro r e; subst r; exact storeTwoAt (width _) span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem stpPost (x : StpPost.Fields) {d : Nat} (al : dbytes (StpPost.dsz x) ∣ d) (o0 : StpPost.ovST x = false) : Replayable (.stpPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StpPost.data x pairLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := []) (q := pairStoreProg (StpPost.dsz x) x.Rn x.Rt x.Rt2 (StpPost.offset x) true true false false (StpPost.tc x)) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StpPost.D false x) = _; unfold StpPost.D; rw [o0]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StpPost.D true x) = _; unfold StpPost.D; rw [o0]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.storePair
  case lse => intro r e; subst r; exact h.lse
  case mem => intro r e; subst r; exact storeTwoAt (width _) span al (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldurb (x : Ldurb.Fields) {d : Nat} : Replayable (.ldurb x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Ldurb.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4619, 4620, 4621]) (q := loadProg 4614 4615 (Ldurb.dsz x) (Ldurb.regsz x) false x.Rn x.Rt (Ldurb.offset x) false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readOffset
  case mem => intro r e; subst r; exact loadOne rfl s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldurh (x : Ldurh.Fields) {d : Nat} (al : 2 ∣ d) : Replayable (.ldurh x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Ldurh.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4622, 4623, 4624]) (q := loadProg 4614 4615 (Ldurh.dsz x) (Ldurh.regsz x) false x.Rn x.Rt (Ldurh.offset x) false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readOffset
  case mem => intro r e; subst r; exact loadOne rfl s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem sturh (x : Sturh.Fields) {d : Nat} (al : dbytes (Sturh.dsz x) ∣ d) : Replayable (.sturh x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle Sturh.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4643, 4644, 4645]) (q := storeProg 4614 4615 (Sturh.dsz x) x.Rn x.Rt (Sturh.offset x) false false false false (x.Rn.toNat != 31)) (by one_case) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writeOffset
  case mem => intro r e; subst r; exact storeOne rfl s2 span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strhPost (x : StrhImmPost.Fields) {d : Nat} (al : dbytes (StrhImmPost.dsz x) ∣ d) (ov : StrhImmPost.overlap x = false) : Replayable (.strhPost x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrhImmPost.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4537, 4538, 4539]) (q := IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 (StrhImmPost.dsz x) x.Rn x.Rt (StrhImmPost.offset x) true true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrhImmPost.D false x) = _; unfold StrhImmPost.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrhImmPost.D true x) = _; unfold StrhImmPost.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writePost
  case mem => intro r e; subst r; exact storeOne rfl s2 span al (by rw [baseEq h]; exact (BitVec.add_zero _).symm)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strbPre (x : StrbImmPre.Fields) {d : Nat} (al : dbytes (StrbImmPre.dsz x) ∣ d) (ov : StrbImmPre.overlap x = false) : Replayable (.strbPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrbImmPre.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4531, 4532, 4533]) (q := IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 (StrbImmPre.dsz x) x.Rn x.Rt (StrbImmPre.offset x) false true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbImmPre.D false x) = _; unfold StrbImmPre.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrbImmPre.D true x) = _; unfold StrbImmPre.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writePre
  case mem => intro r e; subst r; exact storeOne rfl s1 span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem strhPre (x : StrhImmPre.Fields) {d : Nat} (al : dbytes (StrhImmPre.dsz x) ∣ d) (ov : StrhImmPre.overlap x = false) : Replayable (.strhPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle StrhImmPre.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4540, 4541, 4542]) (q := IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 (StrhImmPre.dsz x) x.Rn x.Rt (StrhImmPre.offset x) false true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrhImmPre.D false x) = _; unfold StrhImmPre.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (StrhImmPre.D true x) = _; unfold StrhImmPre.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_STORE) (h.late _ _) ?_
  apply AccessProgram.writePre
  case mem => intro r e; subst r; exact storeOne rfl s2 span al (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrPre (x : LdrImmPre.Fields) {d : Nat} (ov : LdrImmPre.overlap x = false) : Replayable (.ldrPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrImmPre.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4468, 4469, 4470]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrImmPre.dsz x) (LdrImmPre.regsz x) false x.Rn x.Rt (LdrImmPre.offset x) false true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrImmPre.D false x) = _; unfold LdrImmPre.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrImmPre.D true x) = _; unfold LdrImmPre.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPre
  case mem => intro r e; subst r; exact loadOne rfl (size32 _) span (half _) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrbPre (x : LdrbImmPre.Fields) {d : Nat} (ov : LdrbImmPre.overlap x = false) : Replayable (.ldrbPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrbImmPre.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4477, 4478, 4479]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrbImmPre.dsz x) (LdrbImmPre.regsz x) false x.Rn x.Rt (LdrbImmPre.offset x) false true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbImmPre.D false x) = _; unfold LdrbImmPre.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrbImmPre.D true x) = _; unfold LdrbImmPre.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPre
  case mem => intro r e; subst r; exact loadOne rfl s1 span n1 (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldrhPre (x : LdrhImmPre.Fields) {d : Nat} (al : 2 ∣ d) (ov : LdrhImmPre.overlap x = false) : Replayable (.ldrhPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdrhImmPre.data x indexLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := [4486, 4487, 4488]) (q := IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 (LdrhImmPre.dsz x) (LdrhImmPre.regsz x) false x.Rn x.Rt (LdrhImmPre.offset x) false true) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrhImmPre.D false x) = _; unfold LdrhImmPre.D; rw [ov]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdrhImmPre.D true x) = _; unfold LdrhImmPre.D; rw [ov]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.readPre
  case mem => intro r e; subst r; exact loadOne rfl s2 span (fun _ => al) (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
theorem ldpPre (x : LdpPre.Fields) {d : Nat} (al : dbytes (LdpPre.dsz x) = 4 → 4 ∣ d) (o0 : LdpPre.ovWB x = false) (o1 : LdpPre.ovLDP x = false) : Replayable (.ldpPre x) d := by
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have valid := (show Access.Valid E P p _ d from rec.access)
  have span := valid.span
  refine accessSingle LdpPre.data x pairLimits rfl (Limits.ofTest (by decide +kernel)) h.short (by decide +kernel) (by decide +kernel)
    h.kit h.ref h.act (by decide +kernel) (ks := []) (q := pairLoadProg (LdpPre.dsz x) false x.Rn x.Rt x.Rt2 (LdpPre.offset x) false true false false (LdpPre.tc x)) (by
      intro c hc
      cases hc with
      | head => exact ⟨false, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdpPre.D false x) = _; unfold LdpPre.D; rw [o0, o1]; rfl⟩
      | tail _ hc => cases hc with
        | head => exact ⟨true, by change IsaWitness.Forms.Impl.BtiStep.decodePrefix _ _ (LdpPre.D true x) = _; unfold LdpPre.D; rw [o0, o1]; rfl⟩
        | tail _ hc => cases hc) (h.calls _ .MemOp_LOAD) (h.late _ _) ?_
  apply AccessProgram.loadPair
  case lse => intro r e; subst r; exact h.lse
  case mem => intro r e; subst r; exact loadTwo (width _) span al (show Access.Read _ _ _ from valid.permission).clean (by rw [baseEq h]; rfl)
  case sp => intro eq r e; subst r; exact h.stack _ (alignedStack (valid.stack eq))
end CertiFFI.Card.Entry.Replayed
end
