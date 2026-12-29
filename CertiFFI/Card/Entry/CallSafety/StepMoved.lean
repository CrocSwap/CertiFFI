/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdSteps
public import IsaWitness.Release.Export.TwoRunMoved
/-! One recorded step for vector LDR, STR, LDP and STP that move the address register, which may be SP. A move after the access (`Post`) uses the old address
for the access, a move before it (`Pre`) the new one. The first register of a pair goes to the lower address. -/
@[expose] public noncomputable section
open IsaWitness.Release.Export.SvebM1b (run_call)
open IsaWitness.Release.Export.TwoRunMoved
open IsaWitness.Std.Simd (KeepsControls pairPrefixRun readElement writeMem writeThen)
namespace CertiFFI.Card.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.SimdFpPair
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorPairSize pairPrefix readVectorPair writeVectorPair
  vectorPairExit)
open CertiFFI.Card.Walk.Region (Env)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

theorem stepLdpVPost (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : LdpPost.Fields) (cf : classifyForm w = some LdpPost.form) (enc : LdpPost.encode f = w)
    (sz : VectorPairSize) (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false)
    (stack : OpStep.stackOK x.core.sp f.rn) (d e : BitVec (sz.transfer.bytes * 8))
    (lo : ReadGrant s₀ x.core.V (address x f.rn) sz.transfer.bytes d)
    (hi : ReadGrant s₀ x.core.V (address x f.rn + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes e) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀
      (withBase (ldpVResult x f.rt f.rt2 d e) true f.rn (address x f.rn + pairOffset sz f.imm))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr LdpPost.data rfl cf f enc _ _ _
    (ldpPostShape f sz size ne) (withBase_flags (ldpVResult x f.rt f.rt2 d e) _ _ _) ?_
  intro s a u site
  let off := pairOffset sz f.imm
  let k := fun acc base => readVectorPair sz.transfer base acc fun v z =>
    writeVectorPair f.rt.toFin f.rt2.toFin v z (vectorPairExit .postIndexed f.rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := pairPrefixRun .postIndexed .MemOp_LOAD f.rn k u site.enabled (site.spOk stack)
  obtain ⟨mid, t, h₁, h₂, regs, cfg, rd⟩ := site.twoReads (elementWidth sz.transfer) lo hi er em true D
  have start := site.start.same (regs.trans er)
  obtain ⟨b, he, mb, out⟩ := ((start.load f.rt d).load f.rt2 e).exit .postIndexed f.rn (address x f.rn + off)
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans ((writeMem ..).trans (writeMem ..))) cfg rd
    (withBase_view (ldpVResult x f.rt f.rt2 d e) _ _ _))⟩
  change (pairPrefix .postIndexed .MemOp_LOAD f.rn k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by rw [er]; exact site.base f.rn
  rw [base]
  have zero : Sail.BitVec.addInt (address x f.rn) 0 = address x f.rn := by
    simpa using IsaWitness.Std.Mem.Store.addInt_natCast (address x f.rn) 0
  unfold k readVectorPair writeVectorPair
  rw [zero, run_call _ _ _ d mid h₁, IsaWitness.Std.Mem.Store.addInt_natCast, run_call _ _ _ e t h₂, writeThen, writeThen]
  exact he

theorem stepLdpVPre (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : LdpPre.Fields) (cf : classifyForm w = some LdpPre.form) (enc : LdpPre.encode f = w)
    (sz : VectorPairSize) (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false)
    (stack : OpStep.stackOK x.core.sp f.rn) (d e : BitVec (sz.transfer.bytes * 8))
    (lo : ReadGrant s₀ x.core.V (address x f.rn + pairOffset sz f.imm) sz.transfer.bytes d)
    (hi : ReadGrant s₀ x.core.V (address x f.rn + pairOffset sz f.imm + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes e) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀
      (withBase (ldpVResult x f.rt f.rt2 d e) true f.rn (address x f.rn + pairOffset sz f.imm))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr LdpPre.data rfl cf f enc _ _ _
    (ldpPreShape f sz size ne) (withBase_flags (ldpVResult x f.rt f.rt2 d e) _ _ _) ?_
  intro s a u site
  let off := pairOffset sz f.imm
  let k := fun acc base => readVectorPair sz.transfer (base + off) acc fun v z =>
    writeVectorPair f.rt.toFin f.rt2.toFin v z (vectorPairExit .preIndexed f.rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := pairPrefixRun .preIndexed .MemOp_LOAD f.rn k u site.enabled (site.spOk stack)
  obtain ⟨mid, t, h₁, h₂, regs, cfg, rd⟩ := site.twoReads (elementWidth sz.transfer) lo hi er em true D
  have start := site.start.same (regs.trans er)
  obtain ⟨b, he, mb, out⟩ := ((start.load f.rt d).load f.rt2 e).exit .preIndexed f.rn (address x f.rn + off)
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans ((writeMem ..).trans (writeMem ..))) cfg rd
    (withBase_view (ldpVResult x f.rt f.rt2 d e) _ _ _))⟩
  change (pairPrefix .preIndexed .MemOp_LOAD f.rn k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by rw [er]; exact site.base f.rn
  rw [base]
  have zero : Sail.BitVec.addInt (address x f.rn + off) 0 = address x f.rn + off := by
    simpa using IsaWitness.Std.Mem.Store.addInt_natCast (address x f.rn + off) 0
  unfold k readVectorPair writeVectorPair
  rw [zero, run_call _ _ _ d mid h₁, IsaWitness.Std.Mem.Store.addInt_natCast, run_call _ _ _ e t h₂, writeThen, writeThen]
  exact he

open IsaWitness.Std.Simd (singlePrefixRun)
open IsaWitness.Forms.Impl.LdstKit (VectorImmediateMode signedVectorProg vectorImmediatePrefix loadVectorThen storeVectorThen)

theorem stepLdrVPre (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpImmediate.LdrPre.Fields)
    (cf : classifyForm w = some SimdFpImmediate.LdrPre.form)
    (enc : SimdFpImmediate.LdrPre.encode f = w)
    (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn) (d : BitVec (sz.bytes * 8))
    (grant : ReadGrant s₀ x.core.V (address x f.rn + sign_extend f.imm 64) sz.bytes d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withBase (withLoad x f.rt d) true f.rn (address x f.rn + sign_extend f.imm 64))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpImmediate.LdrPre.data rfl
    cf f enc _ _ _ (ldrPreShape f sz size) (withBase_flags (withLoad x f.rt d) _ _ _) ?_
  intro s a u site
  unfold signedVectorProg
  let addr := address x f.rn + sign_extend f.imm 64
  let k := fun acc base => loadVectorThen sz f.rt.toFin (base + sign_extend f.imm 64) acc (vectorPairExit .preIndexed
    f.rn (base + sign_extend f.imm 64))
  obtain ⟨st, D, er, em, run⟩ := singlePrefixRun VectorImmediateMode.preIndexed.first
    VectorImmediateMode.preIndexed.second .MemOp_LOAD f.rn true k u site.enabled (site.spOk stack)
  obtain ⟨t, hr, post, rd, cfg⟩ := readElement site.ready.start site.sep site.exec
    (site.element (elementWidth sz) grant)
    (st := st) (er.trans site.regs) (em.trans site.mem) true D
  have start := site.start.same (post.1.trans er)
  obtain ⟨b, he, mb, out⟩ := (start.load f.rt d).exit .preIndexed f.rn addr
  refine ⟨b, ?_, out.mid (site.readFrame (mb.trans (writeMem ..)) cfg rd
    (withBase_view (withLoad x f.rt d) _ _ _))⟩
  change (vectorImmediatePrefix _ _ .MemOp_LOAD f.rn true k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by
    rw [er]; exact site.base f.rn
  rw [base]
  unfold k loadVectorThen
  rw [run_call _ _ _ d t hr, writeThen]
  exact he

theorem stepStrVPre (good : E.Safe) (det : OpStep.CodeDet E.code)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : SimdFpImmediate.StrPre.Fields)
    (cf : classifyForm w = some SimdFpImmediate.StrPre.form)
    (enc : SimdFpImmediate.StrPre.encode f = w)
    (sz : VectorTransferSize) (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (stack : OpStep.stackOK x.core.sp f.rn) (grant : WriteGrant E s₀ (address x f.rn + sign_extend f.imm 64) sz.bytes) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withBase (withStore x sz f.rt (address x f.rn + sign_extend f.imm 64)) true f.rn (address x f.rn + sign_extend f.imm 64))) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr SimdFpImmediate.StrPre.data rfl
    cf f enc _ _ _ (strPreShape f sz size)
    (withBase_flags (withStore x sz f.rt (address x f.rn + sign_extend f.imm 64)) _ _ _) ?_
  intro s a u site

  let off := sign_extend f.imm 64
  let k := fun acc base => storeVectorThen sz f.rt.toFin (base + off) acc
    (vectorPairExit .preIndexed f.rn (base + off))
  obtain ⟨st, D, er, em, run⟩ := singlePrefixRun VectorImmediateMode.preIndexed.first
    VectorImmediateMode.preIndexed.second .MemOp_STORE f.rn true k u site.enabled (site.spOk stack)
  obtain ⟨t, ht, regs, view⟩ := site.singleStore (elementWidth sz) grant er em true D
    (storeValue x sz f.rt)
  let y := withStore x sz f.rt (address x f.rn + off)
  have next : TransferRegs a t y := ⟨regs.pc, regs.bt, regs.ps, regs.extra, regs.idle,
    regs.gpr, regs.sp, regs.vec⟩
  obtain ⟨b, he, mb, out⟩ := next.exit .preIndexed f.rn (address x f.rn + off)
  refine ⟨b, ?_, out.mid (view.finish mb (withBase_view y _ _ _))⟩
  change (vectorImmediatePrefix _ _ .MemOp_STORE f.rn true k).run u = _
  rw [run]
  have base : IsaWitness.Release.Export.KitLdpPost.baseVal f.rn st.regs = address x f.rn := by rw [er]; exact site.base f.rn
  rw [base]
  unfold k storeVectorThen
  rw [IsaWitness.Release.Export.SvebM1b.run_peek, (site.start.same er).source sz f.rt, run_call _ _ _ () t ht]
  exact he

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export CycleKeepsUser
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorPairSize)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {s : State}
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem ldrVPost (f : SimdFpImmediate.LdrPost.Fields) (h : Site plan E pc next (.ldrVPost f))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : sign_extend f.imm 64 = off) (cf : classifyForm (Listing.Op.ldrVPost f).encode = some SimdFpImmediate.LdrPost.form)
    (sh : shape (.ldrVPost f) = .memory ⟨f.rn, 0, sz.bytes, false, none⟩) (stack : stackOK x.core.sp f.rn)
    (d : BitVec (sz.bytes * 8)) (span : SpanAt scope (Simd.address x f.rn) sz.bytes 1)
    (perm : ReadOK s x.core.V (Simd.address x f.rn) sz.bytes d) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withLoad x f.rt d) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh (BitVec.add_zero _) stack (by decide) span
    ⟨Simd.withBase_view (Simd.withLoad x f.rt d) _ _ _, d, perm⟩
    (Simd.stepLdrVPost h.good h.det h.code after c n h.step k x f cf rfl sz size stack d perm)

theorem strVPost (f : SimdFpImmediate.StrPost.Fields) (h : Site plan E pc next (.strVPost f))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : sign_extend f.imm 64 = off) (cf : classifyForm (Listing.Op.strVPost f).encode = some SimdFpImmediate.StrPost.form)
    (sh : shape (.strVPost f) = .memory ⟨f.rn, 0, sz.bytes, true, none⟩) (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn) sz.bytes 1)
    (perm : WriteNormalOK E s (Simd.address x f.rn) sz.bytes) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withStore x sz f.rt (Simd.address x f.rn)) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh (BitVec.add_zero _) stack (by decide) span
    perm
    (Simd.stepStrVPost h.good h.det h.code after c n h.step k x f cf rfl sz size stack perm)

theorem stpVPre (f : SimdFpPair.StpPre.Fields) (h : Site plan E pc next (.vec (.stpPre f)))
    (x : Simd.Snap) {sz : VectorPairSize} {off : VA} (size : SimdFpPair.pairSize f.opc = some sz)
    (offset : SimdFpPair.pairOffset sz f.imm = off) (cf : classifyForm (Listing.Op.vec (.stpPre f)).encode = some SimdFpPair.StpPre.form)
    (sh : shape (.vec (.stpPre f)) = .memory ⟨f.rn, off, (sz.transfer.bytes + sz.transfer.bytes), true, none⟩) (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn + off) (sz.transfer.bytes + sz.transfer.bytes) 1)
    (perm : Access.WriteGrant E s (Simd.address x f.rn + off) (sz.transfer.bytes + sz.transfer.bytes)) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withPair x sz f.rt f.rt2 (Simd.address x f.rn + off)) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  obtain ⟨first, second⟩ := SimdAccess.pairWrite span perm
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span
    perm.writeNormalOK
    (Simd.stepStpVPreAny h.good h.det h.code after c n h.step k x f cf rfl sz size stack first second)

theorem ldpVPost (f : SimdFpPair.LdpPost.Fields) (h : Site plan E pc next (.ldpVPost f))
    (x : Simd.Snap) {sz : VectorPairSize} {off : VA} (size : SimdFpPair.pairSize f.opc = some sz) (two : SimdFpPair.duplicates f.rt f.rt2 = false)
    (offset : SimdFpPair.pairOffset sz f.imm = off) (cf : classifyForm (Listing.Op.ldpVPost f).encode = some SimdFpPair.LdpPost.form)
    (sh : shape (.ldpVPost f) = .memory ⟨f.rn, 0, (sz.transfer.bytes + sz.transfer.bytes), false, none⟩) (stack : stackOK x.core.sp f.rn)
    (d e : BitVec (sz.transfer.bytes * 8))
    (span : SpanAt scope (Simd.address x f.rn) (sz.transfer.bytes + sz.transfer.bytes) 1)
    (first : ReadOK s x.core.V (Simd.address x f.rn) sz.transfer.bytes d)
    (second : ReadOK s x.core.V (Simd.address x f.rn + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes e) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withLoad (Simd.withLoad x f.rt d) f.rt2 e) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh (BitVec.add_zero _) stack (by decide) span
    ⟨Simd.withBase_view (Simd.withLoad (Simd.withLoad x f.rt d) f.rt2 e) _ _ _, _, SimdAccess.readAppend first second⟩
    (Simd.stepLdpVPost h.good h.det h.code after c n h.step k x f cf rfl sz size two stack d e first second)

theorem stpVPost (f : SimdFpPair.StpPost.Fields) (h : Site plan E pc next (.vec (.stpPost f)))
    (x : Simd.Snap) {sz : VectorPairSize} {off : VA} (size : SimdFpPair.pairSize f.opc = some sz)
    (offset : SimdFpPair.pairOffset sz f.imm = off) (cf : classifyForm (Listing.Op.vec (.stpPost f)).encode = some SimdFpPair.StpPost.form)
    (sh : shape (.vec (.stpPost f)) = .memory ⟨f.rn, 0, (sz.transfer.bytes + sz.transfer.bytes), true, none⟩) (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn) (sz.transfer.bytes + sz.transfer.bytes) 1)
    (perm : Access.WriteGrant E s (Simd.address x f.rn) (sz.transfer.bytes + sz.transfer.bytes)) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withPair x sz f.rt f.rt2 (Simd.address x f.rn)) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  obtain ⟨first, second⟩ := SimdAccess.pairWrite span perm
  exact recordIndexed h.placed h.det h.code c n sh (BitVec.add_zero _) stack (by decide) span
    perm.writeNormalOK
    (Simd.stepStpVPostAny h.good h.det h.code after c n h.step k x f cf rfl sz size stack first second)

theorem ldpVPre (f : SimdFpPair.LdpPre.Fields) (h : Site plan E pc next (.vec (.ldpPre f)))
    (x : Simd.Snap) {sz : VectorPairSize} {off : VA} (size : SimdFpPair.pairSize f.opc = some sz) (two : SimdFpPair.duplicates f.rt f.rt2 = false)
    (offset : SimdFpPair.pairOffset sz f.imm = off) (cf : classifyForm (Listing.Op.vec (.ldpPre f)).encode = some SimdFpPair.LdpPre.form)
    (sh : shape (.vec (.ldpPre f)) = .memory ⟨f.rn, off, (sz.transfer.bytes + sz.transfer.bytes), false, none⟩) (stack : stackOK x.core.sp f.rn)
    (d e : BitVec (sz.transfer.bytes * 8))
    (span : SpanAt scope (Simd.address x f.rn + off) (sz.transfer.bytes + sz.transfer.bytes) 1)
    (first : ReadOK s x.core.V (Simd.address x f.rn + off) sz.transfer.bytes d)
    (second : ReadOK s x.core.V (Simd.address x f.rn + off + BitVec.ofNat 64 sz.transfer.bytes) sz.transfer.bytes e) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withLoad (Simd.withLoad x f.rt d) f.rt2 e) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span
    ⟨Simd.withBase_view (Simd.withLoad (Simd.withLoad x f.rt d) f.rt2 e) _ _ _, _, SimdAccess.readAppend first second⟩
    (Simd.stepLdpVPre h.good h.det h.code after c n h.step k x f cf rfl sz size two stack d e first second)

theorem ldrVPre (f : SimdFpImmediate.LdrPre.Fields) (h : Site plan E pc next (.vec (.ldrPre f)))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : sign_extend f.imm 64 = off) (cf : classifyForm (Listing.Op.vec (.ldrPre f)).encode = some SimdFpImmediate.LdrPre.form)
    (sh : shape (.vec (.ldrPre f)) = .memory ⟨f.rn, off, sz.bytes, false, none⟩) (stack : stackOK x.core.sp f.rn)
    (d : BitVec (sz.bytes * 8))
    (span : SpanAt scope (Simd.address x f.rn + off) sz.bytes 1)
    (perm : ReadOK s x.core.V (Simd.address x f.rn + off) sz.bytes d) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withLoad x f.rt d) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span
    ⟨Simd.withBase_view (Simd.withLoad x f.rt d) _ _ _, d, perm⟩
    (Simd.stepLdrVPre h.good h.det h.code after c n h.step k x f cf rfl sz size stack d perm)

theorem strVPre (f : SimdFpImmediate.StrPre.Fields) (h : Site plan E pc next (.vec (.strPre f)))
    (x : Simd.Snap) {sz : VectorTransferSize} {off : VA} (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (offset : sign_extend f.imm 64 = off) (cf : classifyForm (Listing.Op.vec (.strPre f)).encode = some SimdFpImmediate.StrPre.form)
    (sh : shape (.vec (.strPre f)) = .memory ⟨f.rn, off, sz.bytes, true, none⟩) (stack : stackOK x.core.sp f.rn)
    (span : SpanAt scope (Simd.address x f.rn + off) sz.bytes 1)
    (perm : WriteNormalOK E s (Simd.address x f.rn + off) sz.bytes) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s
      (Simd.withBase (Simd.withStore x sz f.rt (Simd.address x f.rn + off)) true f.rn (Simd.address x f.rn + off))) := by
  subst offset
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  exact recordIndexed h.placed h.det h.code c n sh rfl stack (by decide) span
    perm
    (Simd.stepStrVPre h.good h.det h.code after c n h.step k x f cf rfl sz size stack perm)

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
