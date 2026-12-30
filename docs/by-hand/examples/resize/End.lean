/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.resize.Frame
/-! From each answer to the return. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
noncomputable section
namespace OpenDoor.resize
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Library (LowFloats Way Home)
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open Steps.resize
open IsaWitness.Release.Export.Entry.CallSafety
set_option maxHeartbeats 1500000
variable {E : Env} {plan : AccessPlan} {base : BitVec 64} {s t u v : State} {m : header.Held} {own : Own} {img : Image} {w z : StateSnap} {h : History} {p : BitVec 64}


/-! ## The outcome -/
abbrev Done (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) (h : History) (t : State) :=
  (true = true → header.Follows base own E (exactly value) s m h) ∧
    ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧
      (true = true → header.Arrives base E s t e) ∧
      header.Holds base s own m 96 (regions s m) (block m) h t e
abbrev RestAt (plan : AccessPlan) (base : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  HeapRest plan E (touch s m) (calls base s own) own (Done base E s own m) s

/-- What our function keeps from the way in to its end: the struct's address, the size, the caller's registers, and all memory that is neither the library's nor the stack's. -/
structure Later (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = frameBase s
  x19 : w.g[19] = holder.base s
  x20 : w.g[20] = size s
  saved : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  slots : Slots s w.V
  far : ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack (32 + 64) s q → w.V q = memory s q
theorem Later.regs (L : Later own s w) (same : ∀ j (hj : j < 31), 19 ≤ j → z.g[j] = w.g[j]) (sp : z.sp = w.sp) (V : z.V = w.V) : Later own s z :=
  ⟨sp.trans L.sp, (same 19 (by decide) (by decide)).trans L.x19, (same 20 (by decide) (by decide)).trans L.x20,
   fun j hj lo hi => (same j hj (by omega)).trans (L.saved j hj lo hi), by rw [V]; exact L.slots, by rw [V]; exact L.far⟩
theorem laterEntry (own : Own) (img : Image) (s : State) (m : header.Held) : Later own s (entry img s m) :=
  ⟨(loc0 s).trans (BitVec.add_zero _), (entry_regs img s m).2.2.2.1, (entry_regs img s m).2.2.2.2.1, (entry_regs img s m).2.2.2.2.2, (entry_memory img s m).1,
   fun q _ _ _ no => entry_same img s m q no⟩
theorem laterAlloc (own : Own) (img : Image) (s : State) (m : header.Held) : Later own s (atAlloc img s m) := by
  refine (laterEntry own img s m).regs (fun j hj lo => ?_) rfl rfl
  change (((entry img s m).g.setIfInBounds 1 _).setIfInBounds 2 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
theorem laterRenew (own : Own) (img : Image) (s : State) (m : header.Held) : Later own s (atRenew img s m) := by
  refine (laterEntry own img s m).regs (fun j hj lo => ?_) rfl rfl
  change ((entry img s m).g.setIfInBounds 3 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
theorem laterGive (own : Own) (img : Image) (s : State) (m : header.Held) : Later own s (atGive img s m) := by
  refine (laterEntry own img s m).regs (fun j hj lo => ?_) rfl rfl
  change ((entry img s m).g.setIfInBounds 2 _)[j] = _
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
theorem laterNone (own : Own) (img : Image) (s : State) (m : header.Held) : Later own s (path2.out img (initial s) (old m)) :=
  (laterEntry own img s m).regs (fun _ _ _ => rfl) rfl rfl
theorem Later.afterCall {out w : StateSnap} {changes : BitVec 64 → Prop} (L : Later own s out) (a : Facts E s own m) (after : AfterHeap 64 out changes w)
    (lib : ∀ q, changes q → own.whole q) : Later own s w := by
  have slot {k : Nat} {x : BitVec 64} (fit : k + 8 ≤ 32) (h : Saved.Spill out.V (frameBase s + BitVec.ofNat 64 k) 8 x) : Saved.Spill w.V (frameBase s + BitVec.ofNat 64 k) 8 x :=
    after.slot L.sp a.frame (by decide) (fun q ch inside => a.clear q (Library.frame_stack inside) (lib q ch)) fit h
  exact ⟨after.sp.trans L.sp, (after.saved 19 (by decide) (by decide) (by decide)).trans L.x19, (after.saved 20 (by decide) (by decide) (by decide)).trans L.x20,
    fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (L.saved j hj lo hi),
    ⟨slot (by decide) L.slots.fp, slot (by decide) L.slots.lr, slot (by decide) L.slots.x19, slot (by decide) L.slots.x20⟩, after.far L.sp lib L.far⟩

/-! ## The last instructions -/
/-- `ldp x19, x20, [sp, #16]; ldp x29, x30, [sp], #32`. -/
def pop (s : State) (z : StateSnap) : StateSnap :=
  ⟨(((z.g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 20 s.regs.gpr[20]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30], z.sp + BitVec.ofInt 64 32, z.fl, z.V⟩
/-- `stp x1, x20, [x19]`. -/
def put (z : StateSnap) : StateSnap :=
  ⟨z.g, z.sp, z.fl, patch z.V (baseOf z.g z.sp 19 + BitVec.ofInt 64 0) 16 (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr z.g))
    (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (KitL1.onGpr z.g))).extractLsb' (8 * j) 8)⟩
structure Back (s : State) (w : StateSnap) (x : BitVec 64) : Prop where
  result : w.g[0] = x
  saved : ∀ j (hj : j < 31), 19 ≤ j → w.g[j] = s.regs.gpr[j]
  sp : w.sp = s.regs.SP_EL0
theorem popBack (sp : z.sp = frameBase s) (saved : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → z.g[j] = s.regs.gpr[j]) {x : BitVec 64} (r : z.g[0] = x) : Back s (pop s z) x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pop; simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]; exact r
  · intro j hj lo
    unfold pop
    by_cases e19 : j = 19; · subst j; simp
    by_cases e20 : j = 20; · subst j; simp
    by_cases e29 : j = 29; · subst j; simp
    by_cases e30 : j = 30; · subst j; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact saved _ _ (by omega) (by omega)
  · change z.sp + BitVec.ofInt 64 32 = _
    rw [sp]; exact BitVec.sub_add_cancel _ _
theorem offPatch {V : Bytes} {q : BitVec 64} {n : Nat} {f : Nat → BitVec 8} (no : ¬ bytes p n q) : patch V p n f q = V q := by
  apply ite_eq_right
  intro lt
  exact no ⟨_, lt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
theorem putStore (L : Later own s z) (x1 : z.g[1] = p) :
    Saved.Spill (put z).V (holder.base s + BitVec.ofNat 64 0) 8 p ∧ Saved.Spill (put z).V (holder.base s + BitVec.ofNat 64 8) 8 (size s) :=
  FrameSlots.storePair (V := z.V) ((Versions.storeReg z.g 1 (by decide)).trans x1) ((Versions.storeReg z.g 20 (by decide)).trans L.x20)
    (congrArg (· + BitVec.ofNat 64 0) L.x19)
theorem putOff (L : Later own s z) {q : BitVec 64} (no : ¬ bytes (holder.base s) 16 q) : (put z).V q = z.V q := by
  have addr : baseOf z.g z.sp 19 + BitVec.ofInt 64 0 = holder.base s := (BitVec.add_zero _).trans L.x19
  unfold put
  simp only [addr]
  exact offPatch no
theorem Slots.transport {V W : Bytes} (sl : Slots s V) (eq : ∀ q, Library.Stack 96 s q → W q = V q) : Slots s W := by
  have carry {k : Nat} {x : BitVec 64} (fit : k + 8 ≤ 32) (old : Saved.Spill V (frameBase s + BitVec.ofNat 64 k) 8 x) :
      Saved.Spill W (frameBase s + BitVec.ofNat 64 k) 8 x := by
    intro i hi
    refine (eq _ (Library.frame_stack (F := 32) (room := 64) ?_)).trans (old i hi)
    exact ⟨k + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  exact ⟨carry (by decide) sl.fp, carry (by decide) sl.lr, carry (by decide) sl.x19, carry (by decide) sl.x20⟩

/-- What the two loads from the frame ask. -/
structure CanPop (E : Env) (P : BitVec 64 → Prop) (s t : State) (z : StateSnap) : Prop where
  span20 : SpanAt P (z.sp + BitVec.ofInt 64 (16)) 16 8
  stack : stackOK z.sp 31
  perm20 : ReadOK t z.V (z.sp + BitVec.ofInt 64 (16)) 16 (IsaWitness.Release.Export.SvebM1b.pair16 s.regs.gpr[19] s.regs.gpr[20])
  span21 : SpanAt P z.sp 16 8
  perm21 : ReadOK t z.V z.sp 16 (IsaWitness.Release.Export.SvebM1b.pair16 s.regs.gpr[29] s.regs.gpr[30])
theorem canPop (a : Facts E s own m) (h : History) (sp : z.sp = frameBase s) (sl : Slots s z.V) (st : StaysFor own.leaves s t) : CanPop E (touch s m h) s t z := by
  have grant := st.budget a.frame fun q b => .inl (a.clear q (Library.frame_stack b))
  have sp0 := sp.trans (BitVec.add_zero _).symm
  have p16 : z.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
  exact ⟨stack_scope a h (FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) p16).1, FrameSlots.aligned grant 0 (by decide) sp0,
    FrameSlots.readPair grant (by decide) p16 sl.x19 sl.x20, stack_scope a h (FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp0).1,
    FrameSlots.readPair grant (by decide) sp0 sl.fp sl.lr⟩
/-- What the store into the struct asks. -/
theorem canPut (a : Facts E s own m) (h : History) (L : Later own s z) (st : StaysFor own.leaves s t) :
    SpanAt (touch s m h) (baseOf z.g z.sp 19 + BitVec.ofInt 64 0) 16 8 ∧ WriteNormalOK E t (baseOf z.g z.sp 19 + BitVec.ofInt 64 0) 16 ∧ CanPop E (touch s m h) s t (put z) := by
  have addr : baseOf z.g z.sp 19 + BitVec.ofInt 64 0 = holder.base s + BitVec.ofNat 64 0 := congrArg (· + BitVec.ofNat 64 0) L.x19
  have write := a.box.store (off := 0) (n := 16) (by decide) (by decide)
  have no : ∀ j < 16, ¬ own.whole (holder.base s + BitVec.ofNat 64 0 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_zero]; exact fun j hj => a.boxAway _ ⟨j, hj, rfl⟩
  refine ⟨?_, ?_, canPop a h L.sp (L.slots.transport fun q stk => putOff L (fun b => a.boxFar q b stk)) st⟩
  · rw [addr]
    exact fromAreas a h (a.box.span (w := true) (by simp [regions]; exact .inr rfl) (by decide) (by decide) (by decide)) no
  · rw [addr]
    exact ⟨⟨st.write _ _ (fun j hj => .inl (no j hj)) write.access, write.inW⟩, fun j hj => st.normal _ (.inl (no j hj)) (write.normal j hj)⟩

/-! ## The five ways out -/
structure Ends (w z : StateSnap) (r p : BitVec 64) : Prop where
  x0 : z.g[0] = r
  x1 : z.g[1] = p
  saved : ∀ j (hj : j < 31), 19 ≤ j → z.g[j] = w.g[j]
  sp : z.sp = w.sp
  V : z.V = w.V
theorem one_ (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) g = 1#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 1#64; decide +kernel
theorem zero_ (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) g = 0#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 0, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 0#64; decide +kernel
theorem null_ (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 1⟩ : MoveWide.Fields) g = 0#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 1⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 0#64; decide +kernel
theorem twoSet {g : Vector (BitVec 64) 31} {r p r' p' : BitVec 64} (er : r = r') (ep : p = p') {sp : BitVec 64} {fl fl' : Option (BitVec 4)} {V : Bytes} :
    Ends ⟨g, sp, fl', V⟩ ⟨(g.setIfInBounds 1 p).setIfInBounds 0 r, sp, fl, V⟩ r' p' := by
  subst er ep
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · simp
  · simp (disch := decide) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  · intro j hj lo; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
theorem ends4 (img : Image) (w : StateSnap) : Ends w (path4.after18 img w) 1#64 0#64 := twoSet (one_ _) (null_ _)
theorem ends6 (img : Image) {w : StateSnap} (x0 : w.g[0] = p) : Ends w (path6.after18 img w) 1#64 p := twoSet (one_ _) ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
theorem ends8 (img : Image) {w : StateSnap} (x0 : w.g[0] = p) : Ends w (path8.after18 img w) 1#64 p := twoSet (one_ _) ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
theorem ends5 (img : Image) {w : StateSnap} (x0 : w.g[0] = p) : Ends w (path5.after29 img w) 0#64 p := twoSet (zero_ _) ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
theorem ends7 (img : Image) {w : StateSnap} (x0 : w.g[0] = p) : Ends w (path7.after29 img w) 0#64 p := twoSet (zero_ _) ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
theorem Ends.later {r : BitVec 64} (e : Ends w z r p) (L : Later own s w) : Later own s z := L.regs e.saved e.sp e.V

variable {k : Nat}
theorem out4 (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (h : History) (L : Later own s w) (st : StaysFor own.leaves s t) :
    RecordedContractN plan E (touch s m h) 6 (site img 11) (site img 22) (atSnap t w) (atSnap t (pop s (put (path4.after18 img w)))) := by
  obtain ⟨sp, pe, c⟩ := canPut a h ((ends4 img w).later L) st
  exact path4.body (img := img) l good det t _ w _ _ _ _ sp pe c.span20 c.stack c.perm20 c.span21 c.stack c.perm21
theorem out6 (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (h : History) (L : Later own s w) (st : StaysFor own.leaves s t)
    (x0 : w.g[0] = p) (nz : p ≠ 0#64) :
    RecordedContractN plan E (touch s m h) 6 (site img 16) (site img 22) (atSnap t w) (atSnap t (pop s (put (path6.after18 img w)))) := by
  obtain ⟨sp, pe, c⟩ := canPut a h ((ends6 img x0).later L) st
  have x1 : (path6.after16 img w).g[1] = p := (Vector.getElem_setIfInBounds_self (by decide)).trans ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
  exact path6.body (img := img) l good det t _ w _ _ _ _ ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (decide_eq_false nz)) sp pe c.span20 c.stack c.perm20 c.span21 c.stack c.perm21
theorem out8 (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (h : History) (L : Later own s w) (st : StaysFor own.leaves s t)
    (x0 : w.g[0] = p) (nz : p ≠ 0#64) :
    RecordedContractN plan E (touch s m h) 7 (site img 26) (site img 22) (atSnap t w) (atSnap t (pop s (put (path8.after18 img w)))) := by
  obtain ⟨sp, pe, c⟩ := canPut a h ((ends8 img x0).later L) st
  have x1 : (path8.after27 img w).g[1] = p := (Vector.getElem_setIfInBounds_self (by decide)).trans ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
  exact path8.body (img := img) l good det t _ w _ _ _ _ ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (decide_eq_false nz)) sp pe c.span20 c.stack c.perm20 c.span21 c.stack c.perm21
theorem out5 (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (h : History) (L : Later own s w) (st : StaysFor own.leaves s t)
    (x0 : w.g[0] = 0#64) :
    RecordedContractN plan E (touch s m h) 6 (site img 16) (site img 22) (atSnap t w) (atSnap t (pop s (path5.after29 img w))) := by
  have L' := (ends5 img x0).later L
  have c := canPop a h L'.sp L'.slots st
  have x1 : (path5.after16 img w).g[1] = 0#64 := (Vector.getElem_setIfInBounds_self (by decide)).trans ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
  exact path5.body (img := img) l good det t _ w _ _ _ _ ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (by decide)) c.span20 c.stack c.perm20 c.span21 c.stack c.perm21
theorem out7 (a : Facts E s own m) (l : Steps.resize.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (h : History) (L : Later own s w) (st : StaysFor own.leaves s t)
    (x0 : w.g[0] = 0#64) :
    RecordedContractN plan E (touch s m h) 7 (site img 26) (site img 22) (atSnap t w) (atSnap t (pop s (path7.after29 img w))) := by
  have L' := (ends7 img x0).later L
  have c := canPop a h L'.sp L'.slots st
  have x1 : (path7.after27 img w).g[1] = 0#64 := (Vector.getElem_setIfInBounds_self (by decide)).trans ((Transfer.copyX w.g 0 1 (by decide)).trans x0)
  exact path7.body (img := img) l good det t _ w _ _ _ _ ((CompareValue.cbzX _ 1#5 (by decide) x1).trans (by decide)) c.span20 c.stack c.perm20 c.span21 c.stack c.perm21

/-! ## At the end -/
def finalMem (s : State) (z : StateSnap) : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (z.V q) (memory s q)
theorem finalMem_untagged {q : BitVec 64} (lo : KitMem.Untagged q) : finalMem s z q = z.V q := by simp only [finalMem, ite_eq_left lo]
theorem finalMem_tagged {q : BitVec 64} (hi : ¬ KitMem.Untagged q) : finalMem s z q = memory s q := by simp only [finalMem, ite_eq_right hi]
theorem wordsHeld {x n : BitVec 64} (a : Facts E s own m) (lo : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 0) 8 x) (hi : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 8) 8 n) :
    WrittenBlock s holder (finalMem s w) (#v[x], #v[n], ()) := by
  have copied {i : Nat} (fit : i + 8 ≤ 16) {z : BitVec 64} (spill : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 i) 8 z) :
      Versions.wordView (finalMem s w) (holder.base s + BitVec.ofNat 64 i) 8 z := by
    intro j hj
    obtain ⟨k,hk,e⟩ := subHit (holder.base s) fit hj
    refine (finalMem_untagged ?_).trans (spill j hj)
    rw [e]; exact heap_low a.box.low hk
  refine ⟨Memory.Holds.field (copied (by decide) lo) (Memory.Holds.field (copied (by decide) hi) trivial), ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, trivial⟩, ?_⟩
  intro _ j hj no
  change j < 16 at hj
  exfalso
  apply no
  by_cases h : j < 8
  · exact ⟨⟨0,8,1,[]⟩, List.mem_cons_self, Nat.zero_le _, h⟩
  · exact ⟨⟨8,8,1,[]⟩, List.mem_cons_of_mem _ List.mem_cons_self, Nat.le_of_not_lt h, hj⟩
theorem done {x n r : BitVec 64} {fs : List Fresh} {lost : List (BitVec 64)} {d : State}
    (a : Facts E s own m) (b : Back s w r) (listed : header.Follows base own E (exactly value) s m h)
    (val : exactly value (header.seen s (header.replies own h)) m (.returns ⟨r.extractLsb' 0 32, (), left x n, fs⟩ [] lost))
    (tells : header.Tells (block m) h d (finalMem s w) fs lost)
    (lo : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 0) 8 x) (hi : Saved.Spill w.V (holder.base s + BitVec.ofNat 64 8) 8 n)
    (far : ∀ q, Untagged q → (memory s q).isSome = true → (own.whole q → InBlocks (header.still (block m) h) q) → ¬ Library.Stack 96 s q → ¬ bytes (holder.base s) 16 q → w.V q = memory s q)
    (stop : d.regs._PC = E.ret) (floats : LowFloats s d)
    (st : StaysFor (own.leavesWith (header.still (block m) h)) s t) (snap : atSnap t w d) : Done base E s own m h d := by
  refine ⟨fun _ => listed, _, val, fun _ => ⟨stop, floats⟩, w.g, finalMem s w, tells,
    ⟨st.trans (.ofWalks snap.1), snap.2.1, snap.2.2.1.trans b.sp, trivial, fun q low => (snap.2.2.2.2 q low).trans (finalMem_untagged low).symm⟩,
    fun j hj ge ne => b.saved j hj (by have : 18 ≤ j := ge; omega), by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · change w.g[0].extractLsb' 0 32 = _
    rw [b.result]
  · intro q has outside no
    by_cases low : Untagged q
    · rw [finalMem_untagged low]
      exact far q low has (no rfl) (outside _ List.mem_cons_self rfl) (outside _ (List.mem_cons_of_mem _ List.mem_cons_self) rfl)
    · exact finalMem_tagged low
  · have post : (left x n).Holds base own.errno s (finalMem s w) m :=
      ⟨⟨wordsHeld a lo hi, .inl rfl, trivial⟩, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    cases header.gone (block m) h with
    | nil => exact post
    | cons => exact ⟨_, fun _ _ => rfl, post⟩

structure RunFacts (plan : AccessPlan) (base : BitVec 64) (E : Env) (s : State) (own : Own) : Prop where
  l : Steps.resize.Loaded (image base) plan E
  good : E.Safe
  det : CodeDet E.code
  apart : NoFar plan (calls base s own)
  low : E.ret.toNat < 2^55
  link : s.regs.gpr[30] = E.ret

/-- Success: the struct holds the new block and its size; of the caller's block nothing is left. -/
theorem okEnd_ {fs : List Fresh} (a : Facts E s own m) (r : RunFacts plan base E s own) (L : Later own s w) (e : Ends w z 1#64 p) (st : StaysFor own.leaves s t)
    (listed : header.Follows base own E (exactly value) s m h)
    (val : exactly value (header.seen s (header.replies own h)) m (okEnd m p (size s) fs))
    (none : header.still (block m) h = [])
    (tells : ∀ d, atSnap t (pop s (put z)) d → header.Tells (block m) h d (finalMem s (pop s (put z))) fs (gone m)) :
    RestAt plan base E s own m t h (site (image base) 22) (pop s (put z)) := by
  have L' := e.later L
  have b := popBack (z := put z) L'.sp L'.saved (x := 1#64) e.x0
  refine HeapRest.finish r.good r.det (Layout.checkedRet r.l (i := 22) (by decide +kernel)) r.low ((b.saved 30 (by decide) (by decide)).trans r.link) ?_
  intro d stop floats stays snap
  obtain ⟨lo, hi⟩ := putStore L' e.x1
  refine done a b listed val (tells d snap) lo hi (fun q low has no far off => (putOff L' off).trans (L'.far q low has (fun lib => ?_) far)) stop floats (by rw [none]; exact st) snap
  have := no lib
  rw [none] at this
  obtain ⟨_, mem, _⟩ := this
  cases mem
/-- Failure: nothing has changed, and what the caller handed over is still there. -/
theorem failEnd_ (a : Facts E s own m) (r : RunFacts plan base E s own) (L : Later own s w) (e : Ends w z 0#64 p) (st : StaysFor (own.leavesWith (header.still (block m) h)) s t)
    (listed : header.Follows base own E (exactly value) s m h)
    (val : exactly value (header.seen s (header.replies own h)) m (failEnd m))
    (tells : ∀ d V, header.Tells (block m) h d V [] [])
    (same : ∀ q, Untagged q → (memory s q).isSome = true → own.whole q → InBlocks (header.still (block m) h) q → w.V q = memory s q) :
    RestAt plan base E s own m t h (site (image base) 22) (pop s z) := by
  have L' := e.later L
  have b := popBack L'.sp L'.saved (x := 0#64) e.x0
  refine HeapRest.finish r.good r.det (Layout.checkedRet r.l (i := 22) (by decide +kernel)) r.low ((b.saved 30 (by decide) (by decide)).trans r.link) ?_
  intro d stop floats stays snap
  have there {i : Nat} {x : BitVec 64} (fit : i + 8 ≤ 16) (read : Versions.wordView (memory s) (holder.base s + BitVec.ofNat 64 i) 8 x) :
      Saved.Spill (pop s z).V (holder.base s + BitVec.ofNat 64 i) 8 x := by
    intro j hj
    have hit := subHit (holder.base s) fit hj
    obtain ⟨k, hk, eq⟩ := subHit (holder.base s) fit hj
    have has := read j hj
    exact (L'.far _ (by rw [eq]; exact heap_low a.box.low hk) (by rw [has]; rfl) (a.boxAway _ hit) (a.boxFar _ hit)).trans has
  refine done a b listed val (tells d _) (there (by decide) ((a.box.holds (.inr rfl)).1 0 (by decide))) (there (by decide) ((a.box.holds (.inr rfl)).2.1 0 (by decide)))
    (fun q low has no far _ => ?_) stop floats st snap
  by_cases lib : own.whole q
  · exact (congrFun e.V q).trans (same q low has lib (no lib))
  · exact L'.far q low has lib far
end OpenDoor.resize
end
