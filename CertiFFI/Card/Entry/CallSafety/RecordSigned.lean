/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.RecordHint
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

theorem load {rn : BitVec 5} {off addr : BitVec 64} {size align : Nat}
    {d : BitVec (size*8)} {g sp fl}
    (h : Site plan E pc next op align)
    (sh : shape op = .memory ⟨rn,off,size,false,none⟩)
    (positive : 0 < align) (stack : stackOK a.sp rn)
    (eq : baseOf a.g a.sp rn + off = addr)
    (span : SpanAt scope addr size align) (read : ReadOK s a.V addr size d)
    (step : Timed 1 E pc next (atSnap s a) (atState s g sp fl a.V)) :
    RecordedContractN plan E scope 1 pc next (atSnap s a) (atState s g sp fl a.V) := by
  refine LoadPost.one h.row rfl h.det h.mem step ?_
  intro p pre post code cur
  refine ⟨code,cur,h.hw.ne,RetrySafe.of_word h.nr,?_⟩
  rw [sh]
  change Access.Valid E scope p ⟨rn,off,size,false,none⟩ align
  refine ⟨by rw [pre.2.2.1]; exact stack,positive,?_,?_⟩
  · change SpanAt scope (baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 rn + off) size align
    rw [pre.2.1,pre.2.2.1,eq]
    exact span
  · change Access.Read p (baseOf p.pre.regs.gpr p.pre.regs.SP_EL0 rn + off) size
    rw [pre.2.1,pre.2.2.1,eq]
    exact readOfSnapshots span pre post read

theorem umsubl (x : MultiplySubLong.Umsubl.Fields) (h : Site plan E pc next (.more (.umsubl x)) 1) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (a.g.setIfInBounds x.Rd.toNat (umsublV a.g x)) a.sp a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact noData h rfl (stepUmsublTimed h.good h.det x h.mem after h.hw h.nr h.inc h.cf rfl)

theorem ldrsbPre (x : LdrsbImmPre.Fields) (d : BitVec 8)
    (h : Site plan E pc next (.more (.ldrsbPre x)) 1)
    (hov : LdrsbImmPre.overlap x = false) (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn + LdrsbImmPre.offset x) 1 1)
    (read : ReadOK s a.V (baseOf a.g a.sp x.Rn + LdrsbImmPre.offset x) 1 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (preGpr a.g x.Rn x.Rt (baseOf a.g a.sp x.Rn + LdrsbImmPre.offset x)
        (if LdrsbImmPre.regsz x = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64))
        (if x.Rn.toNat = 31 then (baseOf a.g a.sp x.Rn + LdrsbImmPre.offset x) else a.sp) a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact load (a := a) (off := LdrsbImmPre.offset x) h rfl (by decide) stack rfl span read
    (stepLdrsbPreTimed h.good h.det x d h.mem after h.hw h.nr h.inc h.cf rfl hov stack read)

theorem ldrshPre (x : LdrshImmPre.Fields) (d : BitVec 16)
    (h : Site plan E pc next (.more (.ldrshPre x)) 2)
    (hov : LdrshImmPre.overlap x = false) (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn + LdrshImmPre.offset x) 2 2)
    (read : ReadOK s a.V (baseOf a.g a.sp x.Rn + LdrshImmPre.offset x) 2 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (preGpr a.g x.Rn x.Rt (baseOf a.g a.sp x.Rn + LdrshImmPre.offset x)
        (if LdrshImmPre.regsz x = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64))
        (if x.Rn.toNat = 31 then (baseOf a.g a.sp x.Rn + LdrshImmPre.offset x) else a.sp) a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact load (a := a) (off := LdrshImmPre.offset x) h rfl (by decide) stack rfl span read
    (stepLdrshPreTimed h.good h.det x d h.mem after h.hw h.nr h.inc h.cf rfl hov stack read)

theorem ldrswPre (x : LdrswImmPre.Fields) (d : BitVec 32)
    (h : Site plan E pc next (.more (.ldrswPre x)) 4)
    (hov : LdrswImmPre.overlap x = false) (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (baseOf a.g a.sp x.Rn + LdrswImmPre.offset x) 4 4)
    (read : ReadOK s a.V (baseOf a.g a.sp x.Rn + LdrswImmPre.offset x) 4 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atState s (preGpr a.g x.Rn x.Rt (baseOf a.g a.sp x.Rn + LdrswImmPre.offset x)
        (if LdrswImmPre.regsz x = 64 then d.signExtend 64 else (d.signExtend 32).zeroExtend 64))
        (if x.Rn.toNat = 31 then (baseOf a.g a.sp x.Rn + LdrswImmPre.offset x) else a.sp) a.fl a.V) := by
  obtain ⟨_,after⟩ := h.after
  exact load (a := a) (off := LdrswImmPre.offset x) h rfl (by decide) stack rfl span read
    (stepLdrswPreTimed h.good h.det x d h.mem after h.hw h.nr h.inc h.cf rfl hov stack read)

theorem ldpswOffset (x : LdpswOffset.Fields) (d : BitVec 64)
    (h : Site plan E pc next (.more (.ldpswOffset x)) 4)
    (distinct : LdpswOffset.ovLDP x = false)
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (SignedReads.pairAddr a x.Rn (LdpswOffset.offset x) false) 8 4)
    (read : ReadOK s a.V (SignedReads.pairAddr a x.Rn (LdpswOffset.offset x) false) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atSnap s (SignedReads.pairSnap a x.Rn x.Rt x.Rt2 (LdpswOffset.offset x)
        false (d.extractLsb' 0 32) (d.extractLsb' 32 32))) := by
  obtain ⟨_,after⟩ := h.after
  obtain ⟨lo,hi⟩ := SimdAccess.pairRead (n := 4) span read
  exact load (a := a) (off := LdpswOffset.offset x) h rfl (by decide) stack rfl span read
    (stepLdpswOffsetTimed h.good h.det a x _ _ h.mem after h.hw h.nr h.inc h.cf rfl distinct stack lo hi)

theorem ldpswPre (x : LdpswPre.Fields) (d : BitVec 64)
    (h : Site plan E pc next (.more (.ldpswPre x)) 4)
    (distinct : LdpswPre.ovLDP x = false) (wb : LdpswPre.ovWB x = false)
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (SignedReads.pairAddr a x.Rn (LdpswPre.offset x) false) 8 4)
    (read : ReadOK s a.V (SignedReads.pairAddr a x.Rn (LdpswPre.offset x) false) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atSnap s (SignedReads.pairSnap a x.Rn x.Rt x.Rt2 (LdpswPre.offset x)
        true (d.extractLsb' 0 32) (d.extractLsb' 32 32))) := by
  obtain ⟨_,after⟩ := h.after
  obtain ⟨lo,hi⟩ := SimdAccess.pairRead (n := 4) span read
  by_cases hz : x.Rn.toNat = 31 <;> simp only [SignedReads.pairSnap, SignedReads.update, hz, ite_true, ite_false] <;>
    exact load (a := a) (off := LdpswPre.offset x) h rfl (by decide) stack rfl span read
      (by simpa only [SignedReads.pairSnap, SignedReads.update, hz, ite_true, ite_false] using! stepLdpswPreTimed (s₀ := s) h.good h.det a x _ _ h.mem after h.hw h.nr h.inc h.cf rfl distinct wb stack lo hi)

theorem ldpswPost (x : LdpswPost.Fields) (d : BitVec 64)
    (h : Site plan E pc next (.more (.ldpswPost x)) 4)
    (distinct : LdpswPost.ovLDP x = false) (wb : LdpswPost.ovWB x = false)
    (stack : stackOK a.sp x.Rn)
    (span : SpanAt scope (SignedReads.pairAddr a x.Rn (LdpswPost.offset x) true) 8 4)
    (read : ReadOK s a.V (SignedReads.pairAddr a x.Rn (LdpswPost.offset x) true) 8 d) :
    RecordedContractN plan E scope 1 pc next (atSnap s a)
      (atSnap s (SignedReads.pairSnap a x.Rn x.Rt x.Rt2 (LdpswPost.offset x)
        true (d.extractLsb' 0 32) (d.extractLsb' 32 32))) := by
  obtain ⟨_,after⟩ := h.after
  obtain ⟨lo,hi⟩ := SimdAccess.pairRead (n := 4) span read
  by_cases hz : x.Rn.toNat = 31 <;> simp only [SignedReads.pairSnap, SignedReads.update, hz, ite_true, ite_false] <;>
    exact load (a := a) (off := 0) h rfl (by decide) stack (BitVec.add_zero _) span read
      (by simpa only [SignedReads.pairSnap, SignedReads.update, hz, ite_true, ite_false] using! stepLdpswPostTimed (s₀ := s) h.good h.det a x _ _ h.mem after h.hw h.nr h.inc h.cf rfl distinct wb stack lo hi)

end CertiFFI.Card.Entry.CallSafety.MoreSteps
end
