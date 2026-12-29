/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.RecordOrdered
public import CertiFFI.Card.Entry.CallSafety.RecordSigned

/-! Steps of single instructions on ordinary registers that stand in no `path`: loads with acquire, stores with release, barriers, prefetches,
LDPSW, signed loads that move the pointer before, UMSUBL. `paths` writes one use of these theorems for each such instruction. The state before is `t`, any
state. LDAR, STLR and the like are described for ONE thread: nothing here says which order another thread sees. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.SingleSteps
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Entry.CallSafety.MoreSteps
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
open IsaWitness.Release.Export.KitL1 (onGpr)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {plan : AccessPlan} {E : Env} {pc next : BitVec 64} {op : Listing.Op} {n : Nat}
  {scope : BitVec 64 → Prop} {s : State} {t : StateSnap}

/-- What the kernel computes about the word. -/
def wordOk (op : Listing.Op) : Bool :=
  wordContinuesOk op.encode && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode && decide (classifyForm op.encode = some op.form)

theorem site (good : E.Safe) (det : CodeDet E.code) (row : plan pc = some (op, n)) (mem : E.code pc op.encode)
    (after : ∃ w, E.code next w) (inc : pc + 4 = next) (ok : wordOk op = true) : MoreSteps.Site plan E pc next op n := by
  unfold wordOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨good, det, mem, after, continues_of_ok ok.1.1, ok.1.2, inc, ok.2, row⟩

/-- The same for DMB and ISB: their call of the model is not on the list that `wordContinuesOk` knows. -/
def barrierWordOk (op : Listing.Op) : Bool :=
  barrierOk op.encode && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode && decide (classifyForm op.encode = some op.form)

theorem barrierSite (good : E.Safe) (det : CodeDet E.code) (row : plan pc = some (op, n)) (mem : E.code pc op.encode)
    (after : ∃ w, E.code next w) (inc : pc + 4 = next) (ok : barrierWordOk op = true) : MoreSteps.Site plan E pc next op n := by
  unfold barrierWordOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨good, det, mem, after, barrierContinues ok.1.1, ok.1.2, inc, ok.2, row⟩

/-- What a store of `n` bytes takes from register `rt`; 31 is zero. -/
def low (g : Vector (BitVec 64) 31) (rt : BitVec 5) (n : Nat) : BitVec (n * 8) :=
  ((g[rt.toNat]?).getD 0).extractLsb' 0 (n * 8)

/-- The memory after a store of `d` at `a`. -/
def written (V : Bytes) (a : BitVec 64) (n : Nat) (d : BitVec (n * 8)) : Bytes :=
  patch V a n fun j => d.extractLsb' (8 * j) 8

theorem ldar8 (rn rt : BitVec 5) (d : BitVec (8 * 8))
    (h : MoreSteps.Site plan E pc next (.more (.ldar ⟨1, rn, rt⟩)) 8) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 8 8) (read : ReadOK s t.V (baseOf t.g t.sp rn) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t) (atSnap s ⟨t.g.setIfInBounds rt.toNat (d.zeroExtend 64), t.sp, t.fl, t.V⟩) := by
  have all : ∀ m, m = dbytes (Ordered.LDAR.dsz (⟨1, rn, rt⟩ : Ordered.LDAR.Fields)) → ∀ d : BitVec (m * 8), MoreSteps.Site plan E pc next (.more (.ldar (⟨1, rn, rt⟩ : Ordered.LDAR.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → ReadOK s t.V (baseOf t.g t.sp rn) m d →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s (t.g.setIfInBounds rt.toNat
        (loadVal (Ordered.LDAR.dsz (⟨1, rn, rt⟩ : Ordered.LDAR.Fields)) (Ordered.LDAR.dsz (⟨1, rn, rt⟩ : Ordered.LDAR.Fields)) false (Sail.BitVec.castWidth d))) t.sp t.fl t.V) := by
    rintro _ rfl d h span read
    exact MoreSteps.ldar (s := s) (a := t) (scope := scope) (⟨1, rn, rt⟩ : Ordered.LDAR.Fields) d h stack span read
  have step := all 8 (show 8 = dbytes 64 by decide) d h span read
  have value : loadVal (Ordered.LDAR.dsz (⟨1, rn, rt⟩ : Ordered.LDAR.Fields)) (Ordered.LDAR.dsz (⟨1, rn, rt⟩ : Ordered.LDAR.Fields)) false (Sail.BitVec.castWidth d) = d.zeroExtend 64 := by
    change loadVal 64 64 false (Sail.BitVec.castWidth d) = _
    apply BitVec.eq_of_toNat_eq
    simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  rwa [value] at step

theorem ldar4 (rn rt : BitVec 5) (d : BitVec (4 * 8))
    (h : MoreSteps.Site plan E pc next (.more (.ldar ⟨0, rn, rt⟩)) 4) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 4 4) (read : ReadOK s t.V (baseOf t.g t.sp rn) 4 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t) (atSnap s ⟨t.g.setIfInBounds rt.toNat (d.zeroExtend 64), t.sp, t.fl, t.V⟩) := by
  have all : ∀ m, m = dbytes (Ordered.LDAR.dsz (⟨0, rn, rt⟩ : Ordered.LDAR.Fields)) → ∀ d : BitVec (m * 8), MoreSteps.Site plan E pc next (.more (.ldar (⟨0, rn, rt⟩ : Ordered.LDAR.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → ReadOK s t.V (baseOf t.g t.sp rn) m d →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s (t.g.setIfInBounds rt.toNat
        (loadVal (Ordered.LDAR.dsz (⟨0, rn, rt⟩ : Ordered.LDAR.Fields)) (Ordered.LDAR.dsz (⟨0, rn, rt⟩ : Ordered.LDAR.Fields)) false (Sail.BitVec.castWidth d))) t.sp t.fl t.V) := by
    rintro _ rfl d h span read
    exact MoreSteps.ldar (s := s) (a := t) (scope := scope) (⟨0, rn, rt⟩ : Ordered.LDAR.Fields) d h stack span read
  have step := all 4 (show 4 = dbytes 32 by decide) d h span read
  have value : loadVal (Ordered.LDAR.dsz (⟨0, rn, rt⟩ : Ordered.LDAR.Fields)) (Ordered.LDAR.dsz (⟨0, rn, rt⟩ : Ordered.LDAR.Fields)) false (Sail.BitVec.castWidth d) = d.zeroExtend 64 := by
    change loadVal 32 32 false (Sail.BitVec.castWidth d) = _
    apply BitVec.eq_of_toNat_eq
    simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  rwa [value] at step

theorem ldapr8 (rn rt : BitVec 5) (d : BitVec (8 * 8))
    (h : MoreSteps.Site plan E pc next (.more (.ldapr ⟨1, rn, rt⟩)) 8) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 8 8) (read : ReadOK s t.V (baseOf t.g t.sp rn) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t) (atSnap s ⟨t.g.setIfInBounds rt.toNat (d.zeroExtend 64), t.sp, t.fl, t.V⟩) := by
  have all : ∀ m, m = dbytes (Ordered.LDAPR.dsz (⟨1, rn, rt⟩ : Ordered.LDAPR.Fields)) → ∀ d : BitVec (m * 8), MoreSteps.Site plan E pc next (.more (.ldapr (⟨1, rn, rt⟩ : Ordered.LDAPR.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → ReadOK s t.V (baseOf t.g t.sp rn) m d →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s (t.g.setIfInBounds rt.toNat
        (loadVal (Ordered.LDAPR.dsz (⟨1, rn, rt⟩ : Ordered.LDAPR.Fields)) (Ordered.LDAPR.dsz (⟨1, rn, rt⟩ : Ordered.LDAPR.Fields)) false (Sail.BitVec.castWidth d))) t.sp t.fl t.V) := by
    rintro _ rfl d h span read
    exact MoreSteps.ldapr (s := s) (a := t) (scope := scope) (⟨1, rn, rt⟩ : Ordered.LDAPR.Fields) d h stack span read
  have step := all 8 (show 8 = dbytes 64 by decide) d h span read
  have value : loadVal (Ordered.LDAPR.dsz (⟨1, rn, rt⟩ : Ordered.LDAPR.Fields)) (Ordered.LDAPR.dsz (⟨1, rn, rt⟩ : Ordered.LDAPR.Fields)) false (Sail.BitVec.castWidth d) = d.zeroExtend 64 := by
    change loadVal 64 64 false (Sail.BitVec.castWidth d) = _
    apply BitVec.eq_of_toNat_eq
    simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  rwa [value] at step

theorem ldapr4 (rn rt : BitVec 5) (d : BitVec (4 * 8))
    (h : MoreSteps.Site plan E pc next (.more (.ldapr ⟨0, rn, rt⟩)) 4) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 4 4) (read : ReadOK s t.V (baseOf t.g t.sp rn) 4 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t) (atSnap s ⟨t.g.setIfInBounds rt.toNat (d.zeroExtend 64), t.sp, t.fl, t.V⟩) := by
  have all : ∀ m, m = dbytes (Ordered.LDAPR.dsz (⟨0, rn, rt⟩ : Ordered.LDAPR.Fields)) → ∀ d : BitVec (m * 8), MoreSteps.Site plan E pc next (.more (.ldapr (⟨0, rn, rt⟩ : Ordered.LDAPR.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → ReadOK s t.V (baseOf t.g t.sp rn) m d →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s (t.g.setIfInBounds rt.toNat
        (loadVal (Ordered.LDAPR.dsz (⟨0, rn, rt⟩ : Ordered.LDAPR.Fields)) (Ordered.LDAPR.dsz (⟨0, rn, rt⟩ : Ordered.LDAPR.Fields)) false (Sail.BitVec.castWidth d))) t.sp t.fl t.V) := by
    rintro _ rfl d h span read
    exact MoreSteps.ldapr (s := s) (a := t) (scope := scope) (⟨0, rn, rt⟩ : Ordered.LDAPR.Fields) d h stack span read
  have step := all 4 (show 4 = dbytes 32 by decide) d h span read
  have value : loadVal (Ordered.LDAPR.dsz (⟨0, rn, rt⟩ : Ordered.LDAPR.Fields)) (Ordered.LDAPR.dsz (⟨0, rn, rt⟩ : Ordered.LDAPR.Fields)) false (Sail.BitVec.castWidth d) = d.zeroExtend 64 := by
    change loadVal 32 32 false (Sail.BitVec.castWidth d) = _
    apply BitVec.eq_of_toNat_eq
    simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  rwa [value] at step

theorem ldarb (rn rt : BitVec 5) (d : BitVec (1 * 8))
    (h : MoreSteps.Site plan E pc next (.more (.ldarb ⟨rn, rt⟩)) 1) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 1 1) (read : ReadOK s t.V (baseOf t.g t.sp rn) 1 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t) (atSnap s ⟨t.g.setIfInBounds rt.toNat (d.zeroExtend 64), t.sp, t.fl, t.V⟩) := by
  have all : ∀ m, m = dbytes (8) → ∀ d : BitVec (m * 8), MoreSteps.Site plan E pc next (.more (.ldarb (⟨rn, rt⟩ : Ordered.LDARB.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → ReadOK s t.V (baseOf t.g t.sp rn) m d →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s (t.g.setIfInBounds rt.toNat
        (loadVal (8) (32) false (Sail.BitVec.castWidth d))) t.sp t.fl t.V) := by
    rintro _ rfl d h span read
    exact MoreSteps.ldarb (s := s) (a := t) (scope := scope) (⟨rn, rt⟩ : Ordered.LDARB.Fields) d h stack span read
  have step := all 1 (show 1 = dbytes 8 by decide) d h span read
  have value : loadVal (8) (32) false (Sail.BitVec.castWidth d) = d.zeroExtend 64 := by
    change loadVal 8 32 false (Sail.BitVec.castWidth d) = _
    apply BitVec.eq_of_toNat_eq
    simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  rwa [value] at step

theorem ldarh (rn rt : BitVec 5) (d : BitVec (2 * 8))
    (h : MoreSteps.Site plan E pc next (.more (.ldarh ⟨rn, rt⟩)) 2) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 2 2) (read : ReadOK s t.V (baseOf t.g t.sp rn) 2 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t) (atSnap s ⟨t.g.setIfInBounds rt.toNat (d.zeroExtend 64), t.sp, t.fl, t.V⟩) := by
  have all : ∀ m, m = dbytes (16) → ∀ d : BitVec (m * 8), MoreSteps.Site plan E pc next (.more (.ldarh (⟨rn, rt⟩ : Ordered.LDARH.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → ReadOK s t.V (baseOf t.g t.sp rn) m d →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s (t.g.setIfInBounds rt.toNat
        (loadVal (16) (32) false (Sail.BitVec.castWidth d))) t.sp t.fl t.V) := by
    rintro _ rfl d h span read
    exact MoreSteps.ldarh (s := s) (a := t) (scope := scope) (⟨rn, rt⟩ : Ordered.LDARH.Fields) d h stack span read
  have step := all 2 (show 2 = dbytes 16 by decide) d h span read
  have value : loadVal (16) (32) false (Sail.BitVec.castWidth d) = d.zeroExtend 64 := by
    change loadVal 16 32 false (Sail.BitVec.castWidth d) = _
    apply BitVec.eq_of_toNat_eq
    simp [loadVal, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  rwa [value] at step

theorem stlr8 (rn rt : BitVec 5)
    (h : MoreSteps.Site plan E pc next (.more (.stlr ⟨1, rn, rt⟩)) 8) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 8 8) (perm : WriteNormalOK E s (baseOf t.g t.sp rn) 8) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨t.g, t.sp, t.fl, written t.V (baseOf t.g t.sp rn) 8 (low t.g rt 8)⟩) := by
  have all : ∀ m, m = dbytes (Ordered.STLR.dsz (⟨1, rn, rt⟩ : Ordered.STLR.Fields)) → MoreSteps.Site plan E pc next (.more (.stlr (⟨1, rn, rt⟩ : Ordered.STLR.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → WriteNormalOK E s (baseOf t.g t.sp rn) m →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s t.g t.sp t.fl
        (written t.V (baseOf t.g t.sp rn) m (Sail.BitVec.castWidth (storeData (Ordered.STLR.dsz (⟨1, rn, rt⟩ : Ordered.STLR.Fields)) rt (onGpr t.g))))) := by
    rintro _ rfl h span perm
    exact MoreSteps.stlr (s := s) (a := t) (scope := scope) (⟨1, rn, rt⟩ : Ordered.STLR.Fields) h stack span perm
  have step := all 8 (show 8 = dbytes 64 by decide) h span perm
  have value : (Sail.BitVec.castWidth (storeData (Ordered.STLR.dsz (⟨1, rn, rt⟩ : Ordered.STLR.Fields)) rt (onGpr t.g)) : BitVec (8 * 8)) = low t.g rt 8 := by
    change (Sail.BitVec.castWidth (storeData 64 rt (onGpr t.g)) : BitVec (8 * 8)) = _
    by_cases r : rt.toNat = 31
    · simp [storeData, low, Sail.BitVec.castWidth, r]
    · simp [storeData, low, onGpr, Sail.BitVec.castWidth, r]
  rw [value] at step
  exact step

theorem stlr4 (rn rt : BitVec 5)
    (h : MoreSteps.Site plan E pc next (.more (.stlr ⟨0, rn, rt⟩)) 4) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 4 4) (perm : WriteNormalOK E s (baseOf t.g t.sp rn) 4) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨t.g, t.sp, t.fl, written t.V (baseOf t.g t.sp rn) 4 (low t.g rt 4)⟩) := by
  have all : ∀ m, m = dbytes (Ordered.STLR.dsz (⟨0, rn, rt⟩ : Ordered.STLR.Fields)) → MoreSteps.Site plan E pc next (.more (.stlr (⟨0, rn, rt⟩ : Ordered.STLR.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → WriteNormalOK E s (baseOf t.g t.sp rn) m →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s t.g t.sp t.fl
        (written t.V (baseOf t.g t.sp rn) m (Sail.BitVec.castWidth (storeData (Ordered.STLR.dsz (⟨0, rn, rt⟩ : Ordered.STLR.Fields)) rt (onGpr t.g))))) := by
    rintro _ rfl h span perm
    exact MoreSteps.stlr (s := s) (a := t) (scope := scope) (⟨0, rn, rt⟩ : Ordered.STLR.Fields) h stack span perm
  have step := all 4 (show 4 = dbytes 32 by decide) h span perm
  have value : (Sail.BitVec.castWidth (storeData (Ordered.STLR.dsz (⟨0, rn, rt⟩ : Ordered.STLR.Fields)) rt (onGpr t.g)) : BitVec (4 * 8)) = low t.g rt 4 := by
    change (Sail.BitVec.castWidth (storeData 32 rt (onGpr t.g)) : BitVec (4 * 8)) = _
    by_cases r : rt.toNat = 31
    · simp [storeData, low, Sail.BitVec.castWidth, r]
    · simp [storeData, low, onGpr, Sail.BitVec.castWidth, r, BitVec.extractLsb]
  rw [value] at step
  exact step

theorem stlrb (rn rt : BitVec 5)
    (h : MoreSteps.Site plan E pc next (.more (.stlrb ⟨rn, rt⟩)) 1) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 1 1) (perm : WriteNormalOK E s (baseOf t.g t.sp rn) 1) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨t.g, t.sp, t.fl, written t.V (baseOf t.g t.sp rn) 1 (low t.g rt 1)⟩) := by
  have all : ∀ m, m = dbytes (8) → MoreSteps.Site plan E pc next (.more (.stlrb (⟨rn, rt⟩ : Ordered.STLRB.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → WriteNormalOK E s (baseOf t.g t.sp rn) m →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s t.g t.sp t.fl
        (written t.V (baseOf t.g t.sp rn) m (Sail.BitVec.castWidth (storeData (8) rt (onGpr t.g))))) := by
    rintro _ rfl h span perm
    exact MoreSteps.stlrb (s := s) (a := t) (scope := scope) (⟨rn, rt⟩ : Ordered.STLRB.Fields) h stack span perm
  have step := all 1 (show 1 = dbytes 8 by decide) h span perm
  have value : (Sail.BitVec.castWidth (storeData (8) rt (onGpr t.g)) : BitVec (1 * 8)) = low t.g rt 1 := by
    change (Sail.BitVec.castWidth (storeData 8 rt (onGpr t.g)) : BitVec (1 * 8)) = _
    by_cases r : rt.toNat = 31
    · simp [storeData, low, Sail.BitVec.castWidth, r]
    · simp [storeData, low, onGpr, Sail.BitVec.castWidth, r, BitVec.extractLsb]
  rw [value] at step
  exact step

theorem stlrh (rn rt : BitVec 5)
    (h : MoreSteps.Site plan E pc next (.more (.stlrh ⟨rn, rt⟩)) 2) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 2 2) (perm : WriteNormalOK E s (baseOf t.g t.sp rn) 2) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨t.g, t.sp, t.fl, written t.V (baseOf t.g t.sp rn) 2 (low t.g rt 2)⟩) := by
  have all : ∀ m, m = dbytes (16) → MoreSteps.Site plan E pc next (.more (.stlrh (⟨rn, rt⟩ : Ordered.STLRH.Fields))) m →
      SpanAt scope (baseOf t.g t.sp rn) m m → WriteNormalOK E s (baseOf t.g t.sp rn) m →
      RecordedContractN plan E scope 1 pc next (atSnap s t) (atState s t.g t.sp t.fl
        (written t.V (baseOf t.g t.sp rn) m (Sail.BitVec.castWidth (storeData (16) rt (onGpr t.g))))) := by
    rintro _ rfl h span perm
    exact MoreSteps.stlrh (s := s) (a := t) (scope := scope) (⟨rn, rt⟩ : Ordered.STLRH.Fields) h stack span perm
  have step := all 2 (show 2 = dbytes 16 by decide) h span perm
  have value : (Sail.BitVec.castWidth (storeData (16) rt (onGpr t.g)) : BitVec (2 * 8)) = low t.g rt 2 := by
    change (Sail.BitVec.castWidth (storeData 16 rt (onGpr t.g)) : BitVec (2 * 8)) = _
    by_cases r : rt.toNat = 31
    · simp [storeData, low, Sail.BitVec.castWidth, r]
    · simp [storeData, low, onGpr, Sail.BitVec.castWidth, r, BitVec.extractLsb]
  rw [value] at step
  exact step

theorem ldrsbPre64 (imm : BitVec 9) (rn rt : BitVec 5) (d : BitVec (1 * 8)) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldrsbPre ⟨0, imm, rn, rt⟩)) 1) (known : LdrsbImmPre.offset (⟨0, imm, rn, rt⟩ : LdrsbImmPre.Fields) = off)
    (apart : LdrsbImmPre.overlap (⟨0, imm, rn, rt⟩ : LdrsbImmPre.Fields) = false) (user : rn.toNat ≠ 31) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn + off) 1 1) (read : ReadOK s t.V (baseOf t.g t.sp rn + off) 1 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨(t.g.setIfInBounds rt.toNat (d.signExtend 64)).setIfInBounds rn.toNat (baseOf t.g t.sp rn + off), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldrsbPre (s := s) (a := t) (scope := scope) (⟨0, imm, rn, rt⟩ : LdrsbImmPre.Fields) d h apart stack span read
  have value : (if LdrsbImmPre.regsz (⟨0, imm, rn, rt⟩ : LdrsbImmPre.Fields) = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64) = d.signExtend 64 := rfl
  rw [value, ite_eq_right user] at step
  exact step

theorem ldrsbPre32 (imm : BitVec 9) (rn rt : BitVec 5) (d : BitVec (1 * 8)) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldrsbPre ⟨1, imm, rn, rt⟩)) 1) (known : LdrsbImmPre.offset (⟨1, imm, rn, rt⟩ : LdrsbImmPre.Fields) = off)
    (apart : LdrsbImmPre.overlap (⟨1, imm, rn, rt⟩ : LdrsbImmPre.Fields) = false) (user : rn.toNat ≠ 31) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn + off) 1 1) (read : ReadOK s t.V (baseOf t.g t.sp rn + off) 1 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨(t.g.setIfInBounds rt.toNat ((d.signExtend 32).zeroExtend 64)).setIfInBounds rn.toNat (baseOf t.g t.sp rn + off), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldrsbPre (s := s) (a := t) (scope := scope) (⟨1, imm, rn, rt⟩ : LdrsbImmPre.Fields) d h apart stack span read
  have value : (if LdrsbImmPre.regsz (⟨1, imm, rn, rt⟩ : LdrsbImmPre.Fields) = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64) = (d.signExtend 32).zeroExtend 64 := rfl
  rw [value, ite_eq_right user] at step
  exact step

theorem ldrshPre64 (imm : BitVec 9) (rn rt : BitVec 5) (d : BitVec (2 * 8)) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldrshPre ⟨0, imm, rn, rt⟩)) 2) (known : LdrshImmPre.offset (⟨0, imm, rn, rt⟩ : LdrshImmPre.Fields) = off)
    (apart : LdrshImmPre.overlap (⟨0, imm, rn, rt⟩ : LdrshImmPre.Fields) = false) (user : rn.toNat ≠ 31) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn + off) 2 2) (read : ReadOK s t.V (baseOf t.g t.sp rn + off) 2 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨(t.g.setIfInBounds rt.toNat (d.signExtend 64)).setIfInBounds rn.toNat (baseOf t.g t.sp rn + off), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldrshPre (s := s) (a := t) (scope := scope) (⟨0, imm, rn, rt⟩ : LdrshImmPre.Fields) d h apart stack span read
  have value : (if LdrshImmPre.regsz (⟨0, imm, rn, rt⟩ : LdrshImmPre.Fields) = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64) = d.signExtend 64 := rfl
  rw [value, ite_eq_right user] at step
  exact step

theorem ldrshPre32 (imm : BitVec 9) (rn rt : BitVec 5) (d : BitVec (2 * 8)) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldrshPre ⟨1, imm, rn, rt⟩)) 2) (known : LdrshImmPre.offset (⟨1, imm, rn, rt⟩ : LdrshImmPre.Fields) = off)
    (apart : LdrshImmPre.overlap (⟨1, imm, rn, rt⟩ : LdrshImmPre.Fields) = false) (user : rn.toNat ≠ 31) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn + off) 2 2) (read : ReadOK s t.V (baseOf t.g t.sp rn + off) 2 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨(t.g.setIfInBounds rt.toNat ((d.signExtend 32).zeroExtend 64)).setIfInBounds rn.toNat (baseOf t.g t.sp rn + off), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldrshPre (s := s) (a := t) (scope := scope) (⟨1, imm, rn, rt⟩ : LdrshImmPre.Fields) d h apart stack span read
  have value : (if LdrshImmPre.regsz (⟨1, imm, rn, rt⟩ : LdrshImmPre.Fields) = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64) = (d.signExtend 32).zeroExtend 64 := rfl
  rw [value, ite_eq_right user] at step
  exact step

theorem ldrswPre (imm : BitVec 9) (rn rt : BitVec 5) (d : BitVec (4 * 8)) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldrswPre ⟨imm, rn, rt⟩)) 4) (known : LdrswImmPre.offset (⟨imm, rn, rt⟩ : LdrswImmPre.Fields) = off)
    (apart : LdrswImmPre.overlap (⟨imm, rn, rt⟩ : LdrswImmPre.Fields) = false) (user : rn.toNat ≠ 31) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn + off) 4 4) (read : ReadOK s t.V (baseOf t.g t.sp rn + off) 4 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨(t.g.setIfInBounds rt.toNat (d.signExtend 64)).setIfInBounds rn.toNat (baseOf t.g t.sp rn + off), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldrswPre (s := s) (a := t) (scope := scope) (⟨imm, rn, rt⟩ : LdrswImmPre.Fields) d h apart stack span read
  rw [ite_eq_right user] at step
  exact step

theorem ldpswOffset (imm : BitVec 7) (rt2 rn rt : BitVec 5) (d : BitVec 64) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldpswOffset ⟨imm, rt2, rn, rt⟩)) 4) (known : LdpswOffset.offset (⟨imm, rt2, rn, rt⟩ : LdpswOffset.Fields) = off)
    (apart : LdpswOffset.ovLDP (⟨imm, rt2, rn, rt⟩ : LdpswOffset.Fields) = false) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn + off) 8 4) (read : ReadOK s t.V (baseOf t.g t.sp rn + off) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨(t.g.setIfInBounds rt.toNat ((d.extractLsb' 0 32).signExtend 64)).setIfInBounds rt2.toNat ((d.extractLsb' 32 32).signExtend 64), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldpswOffset (s := s) (a := t) (scope := scope) (⟨imm, rt2, rn, rt⟩ : LdpswOffset.Fields) d h apart stack span read
  simp only [SignedReads.pairSnap, SignedReads.update, SignedReads.put, ite_false, Bool.false_eq_true] at step
  exact step

theorem ldpswPre (imm : BitVec 7) (rt2 rn rt : BitVec 5) (d : BitVec 64) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldpswPre ⟨imm, rt2, rn, rt⟩)) 4) (known : LdpswPre.offset (⟨imm, rt2, rn, rt⟩ : LdpswPre.Fields) = off)
    (apart : LdpswPre.ovLDP (⟨imm, rt2, rn, rt⟩ : LdpswPre.Fields) = false)
    (away : LdpswPre.ovWB (⟨imm, rt2, rn, rt⟩ : LdpswPre.Fields) = false) (user : rn.toNat ≠ 31) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn + off) 8 4) (read : ReadOK s t.V (baseOf t.g t.sp rn + off) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨((t.g.setIfInBounds rt.toNat ((d.extractLsb' 0 32).signExtend 64)).setIfInBounds rt2.toNat ((d.extractLsb' 32 32).signExtend 64)).setIfInBounds rn.toNat (baseOf t.g t.sp rn + off), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldpswPre (s := s) (a := t) (scope := scope) (⟨imm, rt2, rn, rt⟩ : LdpswPre.Fields) d h apart away stack span read
  simp only [SignedReads.pairSnap, SignedReads.update, SignedReads.put, ite_true, ite_eq_right user] at step
  exact step

theorem ldpswPost (imm : BitVec 7) (rt2 rn rt : BitVec 5) (d : BitVec 64) {off : BitVec 64}
    (h : MoreSteps.Site plan E pc next (.more (.ldpswPost ⟨imm, rt2, rn, rt⟩)) 4) (known : LdpswPost.offset (⟨imm, rt2, rn, rt⟩ : LdpswPost.Fields) = off)
    (apart : LdpswPost.ovLDP (⟨imm, rt2, rn, rt⟩ : LdpswPost.Fields) = false)
    (away : LdpswPost.ovWB (⟨imm, rt2, rn, rt⟩ : LdpswPost.Fields) = false) (user : rn.toNat ≠ 31) (stack : stackOK t.sp rn)
    (span : SpanAt scope (baseOf t.g t.sp rn) 8 4) (read : ReadOK s t.V (baseOf t.g t.sp rn) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨((t.g.setIfInBounds rt.toNat ((d.extractLsb' 0 32).signExtend 64)).setIfInBounds rt2.toNat ((d.extractLsb' 32 32).signExtend 64)).setIfInBounds rn.toNat (baseOf t.g t.sp rn + off), t.sp, t.fl, t.V⟩) := by
  subst known
  have step := MoreSteps.ldpswPost (s := s) (a := t) (scope := scope) (⟨imm, rt2, rn, rt⟩ : LdpswPost.Fields) d h apart away stack span read
  simp only [SignedReads.pairSnap, SignedReads.update, SignedReads.put, ite_true, ite_eq_right user] at step
  exact step

/-- UMSUBL xd, wn, wm, xa: xa minus the product of the two numbers of 32 bits without sign, modulo 2^64. -/
theorem umsubl (rm ra rn rd : BitVec 5) (h : MoreSteps.Site plan E pc next (.more (.umsubl ⟨rm, ra, rn, rd⟩)) 1) :
    RecordedContractN plan E scope 1 pc next (atSnap s t)
      (atSnap s ⟨t.g.setIfInBounds rd.toNat (IsaWitness.Release.Export.TwoRunClz.umsublV t.g ⟨rm, ra, rn, rd⟩), t.sp, t.fl, t.V⟩) :=
  MoreSteps.umsubl ⟨rm, ra, rn, rd⟩ h

end CertiFFI.Card.Entry.CallSafety.SingleSteps
end
