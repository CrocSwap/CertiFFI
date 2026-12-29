/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.StepOrdered
public import CertiFFI.Card.Entry.CallSafety.RecordSigned
public import CertiFFI.Card.Entry.CallSafety.StepSigned
public import CertiFFI.Card.Entry.CallSafety.SimdGrants

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.MoreSteps
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Release.Export.TwoRunClz
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

variable {plan : AccessPlan} {E : Env} {pc next : BitVec 64} {op : Listing.Op}
  {scope : BitVec 64 → Prop} {s : State} {a : StateSnap}

open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
open IsaWitness.Forms.Impl.Forms.LoadStore.Ordered

theorem store {rn : BitVec 5} {n : Nat} {V : Bytes}
    (h : Site plan E pc next op n)
    (sh : shape op = .memory ⟨rn,0,n,true,none⟩)
    (positive : 0 < n) (stack : stackOK a.sp rn)
    (span : SpanAt scope (baseOf a.g a.sp rn) n n)
    (wr : WriteNormalOK E s (baseOf a.g a.sp rn) n)
    (step : Timed 1 E pc next (atSnap s a) (atState s a.g a.sp a.fl V)) :
    RecordedContractN plan E scope 1 pc next (atSnap s a) (atState s a.g a.sp a.fl V) :=
  ByteAccess.recordIndexed (a := a) (z := {a with V := V}) h.row h.det h.mem h.hw h.nr sh
    (BitVec.add_zero _) stack positive span wr step

theorem ldar (x : LDAR.Fields) (d : BitVec ((dbytes (LDAR.dsz x)) * 8))
    (h : Site plan E pc next (.more (.ldar x)) (dbytes (LDAR.dsz x)))
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn) (dbytes (LDAR.dsz x)) (dbytes (LDAR.dsz x)))
    (read : ReadOK s a.V (baseOf a.g a.sp x.Rn) (dbytes (LDAR.dsz x)) d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (a.g.setIfInBounds x.Rt.toNat
        (loadVal (LDAR.dsz x) (LDAR.dsz x) false (Sail.BitVec.castWidth d))) a.sp a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact load (off := 0) (a := a) h rfl (by unfold LDAR.dsz; split <;> decide) stack (BitVec.add_zero _) span read
    (stepLdarTimed h.good h.det x d h.mem after h.hw h.nr h.inc h.cf rfl stack span read)

theorem ldarb (x : LDARB.Fields) (d : BitVec ((dbytes 8) * 8))
    (h : Site plan E pc next (.more (.ldarb x)) (dbytes 8))
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn) (dbytes 8) (dbytes 8))
    (read : ReadOK s a.V (baseOf a.g a.sp x.Rn) (dbytes 8) d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (a.g.setIfInBounds x.Rt.toNat
        (loadVal 8 32 false (Sail.BitVec.castWidth d))) a.sp a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact load (off := 0) (a := a) h rfl (by decide) stack (BitVec.add_zero _) span read
    (stepLdarbTimed h.good h.det x d h.mem after h.hw h.nr h.inc h.cf rfl stack span read)

theorem ldarh (x : LDARH.Fields) (d : BitVec ((dbytes 16) * 8))
    (h : Site plan E pc next (.more (.ldarh x)) (dbytes 16))
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn) (dbytes 16) (dbytes 16))
    (read : ReadOK s a.V (baseOf a.g a.sp x.Rn) (dbytes 16) d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (a.g.setIfInBounds x.Rt.toNat
        (loadVal 16 32 false (Sail.BitVec.castWidth d))) a.sp a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact load (off := 0) (a := a) h rfl (by decide) stack (BitVec.add_zero _) span read
    (stepLdarhTimed h.good h.det x d h.mem after h.hw h.nr h.inc h.cf rfl stack span read)

theorem ldapr (x : LDAPR.Fields) (d : BitVec ((dbytes (LDAPR.dsz x)) * 8))
    (h : Site plan E pc next (.more (.ldapr x)) (dbytes (LDAPR.dsz x)))
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn) (dbytes (LDAPR.dsz x)) (dbytes (LDAPR.dsz x)))
    (read : ReadOK s a.V (baseOf a.g a.sp x.Rn) (dbytes (LDAPR.dsz x)) d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (a.g.setIfInBounds x.Rt.toNat
        (loadVal (LDAPR.dsz x) (LDAPR.dsz x) false (Sail.BitVec.castWidth d))) a.sp a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact load (off := 0) (a := a) h rfl (by unfold LDAPR.dsz; split <;> decide) stack (BitVec.add_zero _) span read
    (stepLdaprTimed h.good h.det x d h.mem after h.hw h.nr h.inc h.cf rfl stack span read)

theorem stlr (x : STLR.Fields)
    (h : Site plan E pc next (.more (.stlr x)) (dbytes (STLR.dsz x)))
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn) (dbytes (STLR.dsz x)) (dbytes (STLR.dsz x)))
    (wr : WriteNormalOK E s (baseOf a.g a.sp x.Rn) (dbytes (STLR.dsz x))) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s a.g a.sp a.fl (patch a.V (baseOf a.g a.sp x.Rn) (dbytes (STLR.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := (dbytes (STLR.dsz x)) * 8)
          (storeData (STLR.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8))) := by
  obtain ⟨_,after⟩ := h.after
  exact store (a := a) h rfl (by unfold STLR.dsz; split <;> decide) stack span wr
    (stepStlrTimed h.good h.det x h.mem after h.hw h.nr h.inc h.cf rfl stack span wr)

theorem stlrb (x : STLRB.Fields)
    (h : Site plan E pc next (.more (.stlrb x)) (dbytes 8))
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn) (dbytes 8) (dbytes 8))
    (wr : WriteNormalOK E s (baseOf a.g a.sp x.Rn) (dbytes 8)) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s a.g a.sp a.fl (patch a.V (baseOf a.g a.sp x.Rn) (dbytes 8)
        (fun j => (Sail.BitVec.castWidth (m := (dbytes 8) * 8)
          (storeData 8 x.Rt (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8))) := by
  obtain ⟨_,after⟩ := h.after
  exact store (a := a) h rfl (by decide) stack span wr
    (stepStlrbTimed h.good h.det x h.mem after h.hw h.nr h.inc h.cf rfl stack span wr)

theorem stlrh (x : STLRH.Fields)
    (h : Site plan E pc next (.more (.stlrh x)) (dbytes 16))
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn) (dbytes 16) (dbytes 16))
    (wr : WriteNormalOK E s (baseOf a.g a.sp x.Rn) (dbytes 16)) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s a.g a.sp a.fl (patch a.V (baseOf a.g a.sp x.Rn) (dbytes 16)
        (fun j => (Sail.BitVec.castWidth (m := (dbytes 16) * 8)
          (storeData 16 x.Rt (IsaWitness.Release.Export.KitL1.onGpr a.g))).extractLsb' (8 * j) 8))) := by
  obtain ⟨_,after⟩ := h.after
  exact store (a := a) h rfl (by decide) stack span wr
    (stepStlrhTimed h.good h.det x h.mem after h.hw h.nr h.inc h.cf rfl stack span wr)

theorem dmb (x : IsaWitness.Forms.Impl.Forms.System.Dmb.Fields)
    (h : Site plan E pc next (.more (.dmb x)) 1) :
    RecordedContractN plan E scope 1 pc next (atSnap s a) (atSnap s a) := by
  obtain ⟨_,after⟩ := h.after
  exact noData h rfl (stepDmbTimed h.good h.det x h.mem after h.hw h.nr h.inc h.cf rfl)

theorem isb (x : IsaWitness.Forms.Impl.Forms.System.Isb.Fields)
    (h : Site plan E pc next (.more (.isb x)) 1) :
    RecordedContractN plan E scope 1 pc next (atSnap s a) (atSnap s a) := by
  obtain ⟨_,after⟩ := h.after
  exact noData h rfl (stepIsbTimed h.good h.det x h.mem after h.hw h.nr h.inc h.cf rfl)

end CertiFFI.Card.Entry.CallSafety.MoreSteps
end
