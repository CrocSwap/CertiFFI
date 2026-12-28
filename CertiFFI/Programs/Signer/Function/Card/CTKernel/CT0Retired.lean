/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Retired
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0IndexedFrame
public import CertiFFI.Card.Walk.Site.SiteStpHalf
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0SetupChecks
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LoadFrame
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScalarFrame
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodeVisit

/-! Read the memory views for CT0 directly from the retired instruction. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.TwoRun.ScalarIndex (Op addr base n seen word)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore


open CertiFFI.Card.Entry OSWitness.Machine
open CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun.ScalarIndex hiding Op word

variable {E : Env} {P : BitVec 64 → Prop} {p : RunStep} {c : Context}
  {align : Nat}

open CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg SvebM1b
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Std.Translate (el0ReadByte?)
open IsaWitness.Forms.Impl

private def atRetirement {op : Listing.Op} (h : Retired E P p op align) :
    CertiFFI.Card.Entry.Site :=
  ⟨E,p.pre,p.pre,0,p.pre.regs._PC,SysRun.refl E p.pre,rfl,op.encode,h.code,h.cursor⟩

theorem packedBytes (f : Nat → Option (BitVec 8)) (n : Nat)
    (h : ∀ i < n, (f i).isSome) :
    ∃ v : BitVec (8 * n), ∀ i < n, f i = some (v.extractLsb' (8 * i) 8) := by
  induction n with
  | zero => exact ⟨0,fun _ i => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (h n (by omega))
    rw [Nat.mul_succ,Nat.add_comm (8 * n)]
    refine ⟨b +++ v,?_⟩
    intro i hi
    by_cases e : i = n
    · subst i
      rw [BitVec.extractLsb'_append_eq_left]
      exact hb
    rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    exact hv i (by omega)

theorem pairBytes {f : Nat → Option (BitVec 8)} (h : ∀ i < 16, (f i).isSome) :
    ∃ lo hi : BitVec 64, ∀ i < 16, f i = some ((pair16 lo hi).extractLsb' (8 * i) 8) := by
  obtain ⟨lo,l⟩ := packedBytes f 8 (fun i hi => h i (by omega))
  obtain ⟨hi,r⟩ := packedBytes (fun i => f (8 + i)) 8 (fun i hi => h _ (by omega))
  refine ⟨lo,hi,?_⟩
  intro i hi'
  change f i = some ((hi ++ lo).extractLsb' (8 * i) 8)
  by_cases small : i < 8
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    exact l i small
  rw [BitVec.extractLsb'_append_eq_of_le (by omega),show 8 * i - 8 * 8 = 8 * (i - 8) by omega]
  simpa only [Nat.add_sub_of_le (show 8 ≤ i by omega)] using r (i - 8) (by omega)

theorem setupLdp {x : LdpOffset.Fields} {r0 : Regs}
    (h : Retired E P p (.ldp x) align)
    (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false)
    (cf : classifyForm (LdpOffset.encode x) = some LdpOffset.form)
    (rt : x.Rt.toNat ≠ 31) (rt2 : x.Rt2.toNat ≠ 31)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (LdpOffset.encode x))
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    Setup r0 (seeReset p.post) := by
  let d : Access := ⟨x.Rn,LdpOffset.offset x,16,false,none⟩
  have a := h.access
  simp only [shape,LdpOffset.dsz,sf,↓reduceIte] at a
  have b : d.Valid E P p align := a
  have perm : Access.Read p (d.addr p.pre) d.size := b.permission
  have normal := b.normalAt (atRetirement h) rfl rfl
  obtain ⟨lo,hi,data⟩ := pairBytes (f := fun i =>
    el0ReadByte? (seeReset p.pre) (d.addr p.pre + BitVec.ofNat 64 i)) (fun i hi => perm.readable i hi)
  have drop := IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av
  have guard : PairGuard p.pre (LdpOffset.encode x) x lo hi :=
    ⟨cf,rfl,sf,ov,rt,rt2,h.nr,drop,h.cursor.bt,b.stack,
      h.cursor.sep,data,fun i hi => normal.2 i hi,b.span.low⟩
  have ag := CT0Frames.pairAgreeBase h.cursor.ready guard cyc
  exact init.step h.cursor.ready drop cyc (CT0Frames.walkStep h.cursor.ready av (fun _ a => a) ag cyc init.walk) zero

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate

theorem setupLdr {x : LdrImmU.Fields} {r0 : Regs}
    (h : Retired E P p (.ldrU x) align) (v : x.v = 1#1)
    (cf : classifyForm (LdrImmU.encode x) = some LdrImmU.form)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (LdrImmU.encode x))
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    Setup r0 (seeReset p.post) := by
  let d : Access := ⟨x.Rn,LdrImmU.offset x,n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x),false,none⟩
  have a : d.Valid E P p align := h.access
  have perm : Access.Read p (d.addr p.pre) d.size := a.permission
  have normal := a.normalAt (atRetirement h) rfl rfl
  obtain ⟨_,_,_,b⟩ := h.cursor.ready.start
  have site : LineCert.siteLoadUB (LdrImmU.encode x) LdrImmU.form.seeIndex
      (LdrImmU.dsz x) x.Rn (LdrImmU.offset x) (seeReset p.pre) := by
    refine CertiFFI.Card.Walk.Site.siteLoadUB_of_view (inv := fullInventory)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      _ _ _ _ _ b.H h.cursor.bt h.cursor.sep a.stack ?_ (fun i hi => perm.readable i hi)
      (fun i hi => normal.2 i hi) a.span.low
    simp only [LdrImmU.dsz,v,↓reduceIte]
    decide +kernel
  have ag := CT0LoadFrame.loadAgreeBase LdrImmU.data x LdrImmU.execSpec (LdrImmU.dsz x)
    x.Rn x.Rt (LdrImmU.offset x) [4471,4472,4473] rfl (by
      change IsaWitness.Forms.Impl.LdstKit.loadUProg _ (LdrImmU.regsz x) _ _ _ _ = _
      rw [show LdrImmU.regsz x = 64 by simp [LdrImmU.regsz,v]])
    h.cursor.ready cf rfl rfl site cyc
  exact init.step h.cursor.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep h.cursor.ready av (fun _ a => a) ag cyc init.walk) zero

theorem setupStr {x : StrImmU.Fields} {r0 : Regs}
    (h : Retired E P p (.strU x) (n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x)))
    (cf : classifyForm (StrImmU.encode x) = some StrImmU.form)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (StrImmU.encode x))
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    Setup r0 (seeReset p.post) := by
  let d : Access := ⟨x.Rn,StrImmU.offset x,n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x),true,none⟩
  have a : d.Valid E P p d.size := h.access
  have ok : WriteNormalOK E p.pre (d.addr p.pre) d.size := a.permission
  obtain ⟨_,_,_,b⟩ := h.cursor.ready.start
  have site : LineCert.siteStoreUB (StrImmU.encode x) StrImmU.form.seeIndex
      (StrImmU.dsz x) x.Rn (StrImmU.offset x) (seeReset p.pre) := by
    refine CertiFFI.Card.Walk.Site.siteStoreUB_of_view (inv := fullInventory)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      _ _ _ _ _ b.H h.cursor.bt h.cursor.sep a.stack ok.access.wr ?_ ?_ a.span.low
    · change isAligned (d.addr p.pre) d.size = true
      simp [isAligned,a.span.aligned]
    unfold StrImmU.dsz
    split <;> decide +kernel
  have ag := CT0ScalarFrame.storeAgreeBase StrImmU.data x StrImmU.execSpec (StrImmU.dsz x)
    x.Rn x.Rt (StrImmU.offset x) [4525,4526,4527] rfl rfl h.cursor.ready cf rfl rfl site cyc
  exact init.step h.cursor.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep h.cursor.ready av (fun _ a => a) ag cyc init.walk) zero

theorem retiredLdr {x : LdrImmU.Fields}
    (h : Retired E P p (.ldrU x) align)
    (mode : align = n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) ∨ (n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) = 4 ∧ IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents)) :
    (ldrU x).view c E p.pre := by
  let d : Access := ⟨x.Rn,LdrImmU.offset x,n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x),false,none⟩
  have a : d.Valid E P p align := h.access
  have perm : Access.Read p (d.addr p.pre) d.size := a.permission
  have normal := a.normalAt (atRetirement h) rfl rfl
  have eq : addr (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) (seeReset p.pre) = d.addr p.pre := by
    unfold addr base seen
    simp only [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitLdpPost.baseVal_see]
    rfl
  refine ⟨a.stack,?_⟩
  change Source p.pre (addr (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) (seeReset p.pre)) _
  rw [eq]
  have pos : 0 < n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) := by
    rcases mode with e|⟨e,_⟩
    · exact e ▸ a.positive
    rw [e]; decide
  refine ⟨?_,a.span.low,by simpa only [BitVec.add_zero] using perm.readable 0 pos⟩
  rcases mode with e|⟨e,events⟩
  · exact .inl (by simp [isAligned,← e,a.span.aligned])
  exact .inr ⟨e,events,fun i hi => perm.readable i (by change i < n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x); omega),
    fun i hi => normal.2 i (by change i < n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x); omega)⟩

theorem retiredLdp {x : LdpOffset.Fields}
    (h : Retired E P p (.ldp x) align)
    (sf : x.sf = 1#1) (ov : LdpOffset.ovLDP x = false)
    (mode : align = 8 ∨ LdpExact.NormalEvents) : (load x).view c E p.pre := by
  let d : Access := ⟨x.Rn,LdpOffset.offset x,16,false,none⟩
  have a := h.access
  simp only [shape,LdpOffset.dsz,sf,↓reduceIte] at a
  have b : d.Valid E P p align := a
  have perm : Access.Read p (d.addr p.pre) d.size := b.permission
  have normal := b.normalAt (atRetirement h) rfl rfl
  unfold load
  rw [dite_eq_left ⟨sf,ov⟩]
  have eq : IsaWitness.Release.TwoRun.LdpExact.addr (IsaWitness.Release.TwoRun.LdpExact.offset x sf ov) (seeReset p.pre) = d.addr p.pre := by
    unfold IsaWitness.Release.TwoRun.LdpExact.addr IsaWitness.Release.Export.KitLdpExact.address IsaWitness.Release.TwoRun.LdpExact.seen
    simp only [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
    rfl
  refine ⟨b.stack,?_⟩
  change WideView _ (IsaWitness.Release.TwoRun.LdpExact.addr (IsaWitness.Release.TwoRun.LdpExact.offset x sf ov) (seeReset p.pre))
  rw [eq]
  refine ⟨?_,b.span.low,fun i hi => perm.readable i hi,fun i hi => normal.2 i hi⟩
  rcases mode with rfl|e
  · exact .inl b.span.aligned
  exact .inr e

theorem retiredStr {x : StrImmU.Fields}
    (h : Retired E P p (.strU x) (n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x)))
    (privatePA : ∀ i < n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x), let q := addr (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x) (seeReset p.pre) + BitVec.ofNat 64 i
      P q → ∀ pa upd, IsaWitness.Std.Translate.el0Write? (seeReset p.pre) q =
      some (pa,upd) → c.sec pa) :
    (strU x).view c E p.pre := by
  let d : Access := ⟨x.Rn,StrImmU.offset x,n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x),true,none⟩
  have a : d.Valid E P p d.size := h.access
  have ok : WriteNormalOK E p.pre (d.addr p.pre) d.size := a.permission
  have eq : addr (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x) (seeReset p.pre) = d.addr p.pre := by
    unfold addr base seen
    simp only [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitLdpPost.baseVal_see]
    rfl
  refine ⟨a.stack,?_⟩
  change Target (fun _ => True) c E p.pre (addr (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x) (seeReset p.pre)) d.size d.size
  rw [eq]
  refine ⟨trivial,by simp [isAligned,a.span.aligned],ok,?_⟩
  rw [eq] at privatePA
  intro i hi
  obtain ⟨⟨pa,upd⟩,e⟩ := Option.isSome_iff_exists.mp (ok.access.wr i hi)
  exact ⟨pa,upd,e,fun pub => pub (privatePA i hi (a.span.covers i hi) pa upd e)⟩

def pilotCheck : Listing.Op → Bool
  | .stp x => memCheck (StpOffset.encode x) && decide (x.sf = 1#1 ∧
      StpOffset.ovST x = false ∧ classifyForm (StpOffset.encode x) = some StpOffset.form)
  | .ldp x => memCheck (LdpOffset.encode x) && decide (x.sf = 1#1 ∧
      LdpOffset.ovLDP x = false ∧ classifyForm (LdpOffset.encode x) = some LdpOffset.form ∧
      x.Rt.toNat ≠ 31 ∧ x.Rt2.toNat ≠ 31)
  | .ldrU x => memCheck (LdrImmU.encode x) && decide (x.v = 1#1 ∧
      classifyForm (LdrImmU.encode x) = some LdrImmU.form)
  | .strU x => memCheck (StrImmU.encode x) && decide (classifyForm (StrImmU.encode x) = some StrImmU.form)
  | .stpPre x => memCheck (StpPre.encode x) && decide (x.sf = 1#1 ∧
      StpPre.ovST x = false ∧ x.Rn.toNat = 31 ∧ (StpPre.offset x).toNat % 16 = 0 ∧
      classifyForm (StpPre.encode x) = some StpPre.form)
  | .ldpPost x => memCheck (LdpPost.encode x) && decide (x.sf = 1#1 ∧
      LdpPost.ovWB x = false ∧ LdpPost.ovLDP x = false ∧ x.Rn.toNat = 31 ∧
      classifyForm (LdpPost.encode x) = some LdpPost.form)
  | op => (match CertiFFI.Card.Entry.shape op with
    | .noData => true
    | _ => false) && regCheck op.encode

def pilotAlign : Listing.Op → Nat
  | .stp _ | .ldp _ | .stpPre _ | .ldpPost _ => 8
  | .ldrU x => n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x)
  | .strU x => n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x)
  | _ => 1

def StorePrivate (c : Context) (P : BitVec 64 → Prop) (s : State) (op : Listing.Op) :=
  ∀ d : Access, CertiFFI.Card.Entry.shape op = .memory d → d.write = true →
    ∀ i < d.size, let q := d.addr s + BitVec.ofNat 64 i
      P q → ∀ pa upd, IsaWitness.Std.Translate.el0Write? (seeReset s) q =
        some (pa,upd) → c.sec pa

private theorem wideStorePair {x : StpOffset.Fields} (sf : x.sf = 1#1) :
    storePair x = store x := by
  cases x
  simp only at sf
  subst_vars
  rfl

theorem retiredStp {x : StpOffset.Fields} (point : Point) (h : Retired E P p (.stp x) 8)
    (priv : StorePrivate c P p.pre (.stp x))
    (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (cf : classifyForm (StpOffset.encode x) = some StpOffset.form)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (StpOffset.encode x))
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup c.r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    (rule point (.stp x)).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  let d : Access := ⟨x.Rn,StpOffset.offset x,16,true,none⟩
  have sh : CertiFFI.Card.Entry.shape (.stp x) = .memory d := by
    simp only [CertiFFI.Card.Entry.shape,StpOffset.dsz,sf,↓reduceIte]
    rfl
  have a := h.access
  rw [sh] at a
  have b : d.Valid E P p 8 := a
  have ok : WriteNormalOK E p.pre (d.addr p.pre) 16 := b.permission
  have al : isAligned (d.addr p.pre) 8 = true := by simp [isAligned,b.span.aligned]
  constructor
  · change (storePair x).view c E p.pre
    rw [wideStorePair sf]
    unfold store
    rw [dite_eq_left ⟨sf,ov⟩]
    refine ⟨b.stack,?_⟩
    change WriteView c E p.pre (IsaWitness.Release.TwoRun.StpWord.addr x (seeReset p.pre))
    have eq : IsaWitness.Release.TwoRun.StpWord.addr x (seeReset p.pre) = d.addr p.pre := by
      unfold IsaWitness.Release.TwoRun.StpWord.addr IsaWitness.Release.TwoRun.StpWord.seen
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
      rfl
    rw [eq]
    refine ⟨ok,al,?_⟩
    intro i hi
    obtain ⟨⟨pa,upd⟩,e⟩ := Option.isSome_iff_exists.mp (ok.access.wr i hi)
    exact ⟨pa,upd,e,fun pub => pub (priv d sh rfl i hi (b.span.covers i hi) pa upd e)⟩
  obtain ⟨_,_,_,start⟩ := h.cursor.ready.start
  have site := CertiFFI.Card.Walk.Site.siteStpOffHalf_of_view (inv := fullInventory)
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    (StpOffset.encode x) x start.H h.cursor.bt h.cursor.sep b.stack
    ok.access.wr (b.normalAt (atRetirement h) rfl rfl).2 al b.span.low
  have ag := CT0Frames.storeAgree h.cursor.ready cf rfl sf ov site cyc
  exact init.step h.cursor.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep h.cursor.ready av (fun _ a => a) ag cyc init.walk) zero

theorem retiredStpPre {x : StpPre.Fields} (point : Point) (h : Retired E P p (.stpPre x) 8)
    (priv : StorePrivate c P p.pre (.stpPre x))
    (sf : x.sf = 1#1) (ov : StpPre.ovST x = false)
    (sp : x.Rn.toNat = 31) (off : (StpPre.offset x).toNat % 16 = 0)
    (cf : classifyForm (StpPre.encode x) = some StpPre.form)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (StpPre.encode x))
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup c.r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    (rule point (.stpPre x)).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  let d : Access := ⟨x.Rn,StpPre.offset x,16,true,none⟩
  have sh : CertiFFI.Card.Entry.shape (.stpPre x) = .memory d := by
    simp only [CertiFFI.Card.Entry.shape,StpPre.dsz,sf,↓reduceIte]
    rfl
  have a := h.access
  rw [sh] at a
  have b : d.Valid E P p 8 := a
  have ok : WriteNormalOK E p.pre (d.addr p.pre) 16 := b.permission
  have al : isAligned (d.addr p.pre) 8 = true := by simp [isAligned,b.span.aligned]
  constructor
  · change (push x).view c E p.pre
    unfold push
    rw [dite_eq_left ⟨sf,ov,sp⟩]
    refine ⟨b.stack,?_⟩
    change WriteView c E p.pre (IsaWitness.Release.TwoRun.StpPreWord.addr x (seeReset p.pre))
    have eq : IsaWitness.Release.TwoRun.StpPreWord.addr x (seeReset p.pre) = d.addr p.pre := by
      unfold IsaWitness.Release.TwoRun.StpPreWord.addr IsaWitness.Release.TwoRun.StpPreWord.seen
      rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see]
      rfl
    rw [eq]
    refine ⟨ok,al,?_⟩
    intro i hi
    obtain ⟨⟨pa,upd⟩,e⟩ := Option.isSome_iff_exists.mp (ok.access.wr i hi)
    exact ⟨pa,upd,e,fun pub => pub (priv d sh rfl i hi (b.span.covers i hi) pa upd e)⟩
  obtain ⟨_,_,_,start⟩ := h.cursor.ready.start
  have full : isAligned (d.addr p.pre) 16 = true := by
    have eq : Align_bits p.pre.regs.SP_EL0 16 = p.pre.regs.SP_EL0 := by
      symm
      simpa using b.stack sp
    have lo := alignBits16_toNat p.pre.regs.SP_EL0
    rw [eq] at lo
    simp only [isAligned,Access.addr,d,CertiFFI.Card.Walk.OpStep.baseOf,sp,↓reduceIte,
      BitVec.toNat_add,beq_iff_eq]
    omega
  have site := CertiFFI.Card.Walk.Site.siteStpPre_of_view fullInventory
    IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
    (StpPre.encode x) x start.H h.cursor.bt h.cursor.sep b.stack
    ok.access.wr full b.span.low
  have ag := CT0Frames.pushAgree h.cursor.ready cf rfl sf ov sp site cyc
  exact init.step h.cursor.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep h.cursor.ready av (fun _ a => a) ag cyc init.walk) zero

theorem retiredLdpPost {x : LdpPost.Fields} (point : Point) (h : Retired E P p (.ldpPost x) 8)
    (sf : x.sf = 1#1) (wb : LdpPost.ovWB x = false) (ov : LdpPost.ovLDP x = false)
    (sp : x.Rn.toNat = 31) (cf : classifyForm (LdpPost.encode x) = some LdpPost.form)
    (av : FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ _root_.CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs.walkLocs) (LdpPost.encode x))
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup c.r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    (rule point (.ldpPost x)).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  let d : Access := ⟨x.Rn,0,16,false,none⟩
  have a := h.access
  simp only [shape,LdpPost.dsz,sf,↓reduceIte] at a
  have b : d.Valid E P p 8 := a
  have perm : Access.Read p (d.addr p.pre) d.size := b.permission
  have normal := b.normalAt (atRetirement h) rfl rfl
  have base : d.addr p.pre = IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn (seeReset p.pre).regs := by
    change _ + (0#64) = _
    rw [BitVec.add_zero]
    rfl
  constructor
  · change (pop x).view c E p.pre
    unfold pop
    erw [dite_eq_left (show x.sf = 1#1 ∧ LdpPost.ovWB x = false ∧ LdpPost.ovLDP x = false ∧
      x.Rn.toNat = 31 from ⟨sf,wb,ov,sp⟩)]
    let z := IsaWitness.Release.TwoRun.LdpExact.postIndex x sf wb ov
    have eq : IsaWitness.Release.TwoRun.LdpExact.addr z (seeReset p.pre) = d.addr p.pre := by
      unfold IsaWitness.Release.TwoRun.LdpExact.addr IsaWitness.Release.Export.KitLdpExact.address IsaWitness.Release.TwoRun.LdpExact.seen
      rw [base,IsaWitness.Release.Export.KitLdpPost.baseVal_see]
      rfl
    refine ⟨b.stack,?_⟩
    have sz : IsaWitness.Release.TwoRun.LdpExact.len z = 16 := by
      unfold IsaWitness.Release.TwoRun.LdpExact.len
      rw [show z.width = 64 from rfl]
      exact (rfl : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16)
    erw [sz,eq]
    exact ⟨b.span.aligned,b.span.low,fun i hi => perm.readable i hi,fun i hi => normal.2 i hi⟩
  obtain ⟨lo,hi,data⟩ := pairBytes (f := fun i =>
    el0ReadByte? (seeReset p.pre) (d.addr p.pre + BitVec.ofNat 64 i)) (fun i hi => perm.readable i hi)
  obtain ⟨_,_,_,start⟩ := h.cursor.ready.start
  have site := LineCert.siteLdpPost_of_view fullInventory IsaWitness.Export.C2.cfgAtControlLocal
    IsaWitness.Export.S4.s4_fetchInstr x lo hi (LdpPost.encode x) start.H h.cursor.bt b.stack
    (by rw [← base]; exact ⟨h.cursor.sep,data,fun i hi => normal.2 i hi,b.span.low⟩)
  have ag := CT0Frames.popAgree h.cursor.ready cf rfl sf wb ov sp site cyc
  exact init.step h.cursor.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep h.cursor.ready av (fun _ a => a) ag cyc init.walk) zero

theorem pilotStep {op : Listing.Op} (point : Point) (ok : pilotCheck op = true)
    (h : Retired E P p op (pilotAlign op)) (priv : StorePrivate c P p.pre op)
    (branch : ∀ x, op = .condBranch x → Fixed point p.pre)
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup c.r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    (rule point op).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  unfold pilotCheck at ok
  split at ok
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,sf,ov,cf⟩ := ok
    exact retiredStp point h priv sf ov cf (memAvoidOfCheck m rfl) cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,sf,ov,cf,rt,rt2⟩ := ok
    exact ⟨retiredLdp h sf ov (.inl rfl),setupLdp h sf ov cf rt rt2 (memAvoidOfCheck m rfl) cyc init zero⟩
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,v,cf⟩ := ok
    exact ⟨retiredLdr h (.inl rfl),setupLdr h v cf (memAvoidOfCheck m rfl) cyc init zero⟩
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf⟩ := ok
    exact ⟨retiredStr h (priv _ rfl rfl),setupStr h cf (memAvoidOfCheck m rfl) cyc init zero⟩
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,sf,ov,sp,off,cf⟩ := ok
    exact retiredStpPre point h priv sf ov sp off cf (memAvoidOfCheck m rfl) cyc init zero
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,sf,wb,ov,sp,cf⟩ := ok
    exact retiredLdpPost point h sf wb ov sp cf (memAvoidOfCheck m rfl) cyc init zero
  · rename_i noStore noPair noRead noWrite noPush noPop
    obtain ⟨plain,reg⟩ := Bool.and_eq_true_iff.mp ok
    have av := regAvoidOfCheck (w := op.encode) reg rfl
    refine ⟨?_,init.step h.cursor.ready (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
      (CT0Frames.walkRegStep h.cursor.ready av cyc init.walk) zero⟩
    cases op <;> first
      | exact True.intro
      | exact branch _ rfl
      | exact False.elim (Bool.false_ne_true plain)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
