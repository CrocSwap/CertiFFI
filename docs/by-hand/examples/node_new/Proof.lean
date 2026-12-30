/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import OpenDoor.node_new
import OpenDoor.fresh
import OpenDoor.node_new.Paths
import OpenDoor.fresh.Paths
/-! WHAT IT DOES NOT SAY: that NULL comes only if `malloc` answered NULL. A function that always answers NULL would fit, too. (`listed` in the header lets a statement see the answers of `malloc`. This example leaves it out.)
`OpenDoor.fresh.code` is the code file of the helper, written by the tool.
Our own example: `malloc` is called INSIDE a helper, and the helper is proved along.
  void *fresh(size_t size) { unsigned long *p = malloc(size); if (p) *p = 0; return p; }
  struct node *node_new(unsigned long value) { struct node *p = fresh(16); if (!p) return NULL; p->value = value; return p; }
CONDITIONAL on `malloc`: assumed, not proved. `fresh` is NOT assumed. -/
noncomputable section
namespace OpenDoor.node_new
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The only call stands in the helper, at 0x10000878. 4608 bytes of stack are the author's number; a small number assumes more. The `malloc` of glibc 2.39 can need 1,568 bytes, in a rare case about 4,400. -/
def malloc : Assumption := { entry := .at_ 0x10006ab0, room := 4608, calls := [0x10000878], outside := .system (.gives (.reg 0)), says := .library .malloc }
/-- x0 is a number. `fresh` is known code. -/
abbrev header : Header := { code := fun _ => code, reaches := fun _ => [OpenDoor.fresh.code], assumed := [malloc], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The node, lowest byte first: `next` is NULL, then `value`. -/
def node (value : BitVec 64) : List (BitVec 8) := List.replicate 8 0 ++ (List.range 8).map fun i => value.extractLsb' (8 * i) 8
def nothing : header.Left := ⟨(), (), (), (), (), ()⟩
/-- NULL, and nothing is left behind; or the address of ONE new block that is ours: 16 bytes, aligned to 16, `next` = NULL, `value` = the argument. The caller must free it. -/
def value (x : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  e = .returns ⟨0#64, (), nothing, []⟩ ∨ ∃ p : BitVec 64, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ e = .returns ⟨p, (), nothing, [⟨p, (node (x.x 0)).map some⟩]⟩
/-- 32 bytes of our own frame, 16 of the helper's, 4608 for malloc. -/
theorem header_sound : header.sound 4656 = true := by decide +kernel

variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
abbrev given (s : State) : BitVec 64 := arg 64 s 0
abbrev calls (s : State) (own : Own) := [malloc.far 0 own s]
abbrev touch (s : State) (m : header.Held) := header.scope (header.allAreas 0 s () 4656 m ++ []) []
/-- Two frames: 32 bytes of `node_new` from 16 on, 16 bytes of `fresh` below. -/
abbrev low (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 48
abbrev targets : List (BitVec 64) := [0x10006ab0]
abbrev atN (i : Nat) : BitVec 64 := Steps.node_new.site image i
abbrev atF (i : Nat) : BitVec 64 := OpenDoor.fresh.Steps.fresh.site OpenDoor.fresh.image i
abbrev LoadedN (plan : AccessPlan) (E : Env) := Steps.node_new.Loaded image plan E
abbrev LoadedF (plan : AccessPlan) (E : Env) := OpenDoor.fresh.Steps.fresh.Loaded OpenDoor.fresh.image plan E

theorem noFar (only : OnlyThese plan [code, OpenDoor.fresh.code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  have outside : ∀ c ∈ [code, OpenDoor.fresh.code], ∀ i < c.text.count, 0x10006ab0#64 ≠ Layout.pc c.pc c.text i := by
    intro c mc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl <;> decide +kernel
  obtain rfl := List.mem_singleton.mp mf
  exact outside c mc i hi e

/-! ## A block of `n` bytes that has just come from malloc -/
/-- An aligned word inside it may be written. -/
theorem block_store {t : State} {p e : BitVec 64} {n k : Nat} {P : BitVec 64 → Prop} (u : Usable t p n) (reach : ∀ q, Claim.bytes p n q → KitMem.TagClosed E.writes q)
    (al : p.toNat % 8 = 0) (fit : k + 8 ≤ n) (lane : k % 8 = 0) (h : e = p + BitVec.ofNat 64 k) (inP : ∀ q, Claim.bytes p n q → P q) :
    CertiFFI.Card.Interrupt.SpanAt P e 8 8 ∧ WriteNormalOK E t e 8 := by
  subst h
  have lowp := u.read.low
  have addr : (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have step : ∀ i, p + BitVec.ofNat 64 k + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (k + i) := fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨⟨by rw [addr]; omega, by rw [addr]; omega, fun i hi => ?_⟩, ⟨⟨StoreAccess.ofBytes (by rw [addr]; omega) fun j hj => ?_, ?_⟩, fun j hj => ?_⟩⟩
  · rw [step]; exact inP _ ⟨k + i, by omega, rfl⟩
  · rw [step]; exact u.write _ (by omega)
  · rintro q ⟨j, hj, tag⟩
    rw [step] at tag
    obtain ⟨y, hy, eq⟩ := reach _ ⟨k + j, by omega, rfl⟩
    exact ⟨y, hy, tag.trans eq⟩
  · rw [step]; exact u.read.normal _ (by omega)

/-- The store changes nothing outside the block. -/
theorem off_patch {V : Bytes} {p e q : BitVec 64} {n k : Nat} {f : Nat → BitVec 8} (h : e = p + BitVec.ofNat 64 k) (fit : k + 8 ≤ n) (no : ¬ Claim.bytes p n q) :
    patch V e 8 f q = V q := by
  subst h
  unfold patch
  rw [if_neg]
  intro lt
  refine no ⟨k + (q - (p + BitVec.ofNat 64 k)).toNat, by omega, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem spill_off {V : Bytes} {p e a : BitVec 64} {n k : Nat} {x : BitVec 64} {f : Nat → BitVec 8} (h : e = p + BitVec.ofNat 64 k) (fit : k + 8 ≤ n)
    (no : ∀ i < 8, ¬ Claim.bytes p n (a + BitVec.ofNat 64 i)) (slot : Saved.Spill V a 8 x) : Saved.Spill (patch V e 8 f) a 8 x :=
  fun i hi => (off_patch h fit (no i hi)).trans (slot i hi)

theorem node_length (v : BitVec 64) : ((node v).map some).length = 16 := by simp [node]
theorem node_low (v : BitVec 64) : ∀ i < 8, ((node v).map some)[i]? = some (some 0#8) := by
  intro i hi
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
theorem node_high (v : BitVec 64) : ∀ j < 8, ((node v).map some)[8 + j]? = some (some (v.extractLsb' (8 * j) 8)) := by
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
/-- The two words are the node, byte by byte. -/
theorem node_bytes {V : Bytes} {p v : BitVec 64} (next : Saved.Spill V (p + BitVec.ofNat 64 0) 8 0#64) (val : Saved.Spill V (p + BitVec.ofNat 64 8) 8 v) :
    ∀ (i : Nat) (b : BitVec 8), ((node v).map some)[i]? = some (some b) → V (p + BitVec.ofNat 64 i) = some b := by
  intro i b hb
  have hi : i < 16 := by have := (List.getElem?_eq_some_iff.mp hb).1; rwa [node_length] at this
  by_cases lt : i < 8
  · have at_ := next i lt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add] at at_
    rw [node_low v i lt] at hb
    obtain rfl : 0#8 = b := Option.some.inj (Option.some.inj hb)
    exact at_.trans (by simp)
  · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
    have hj : j < 8 := by omega
    have at_ := val j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at at_
    rw [node_high v j hj] at hb
    obtain rfl := Option.some.inj (Option.some.inj hb)
    exact at_

/-- The view after `stp x29, x30`, and after a store of register `r`. -/
abbrev pairAt (V : Bytes) (e : BitVec 64) (g : Vector (BitVec 64) 31) : Bytes :=
  patch V e 16 (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr g))).extractLsb' (8 * j) 8)
abbrev wordAt (V : Bytes) (e : BitVec 64) (g : Vector (BitVec 64) 31) (r : BitVec 5) : Bytes :=
  patch V e 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 r (KitL1.onGpr g))).extractLsb' (8 * j) 8)

theorem sixteen (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) g = 16#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 16#64
  decide +kernel

/-! ## What stays as it was -/
/-- From the first store on: the registers x20 to x28, the three saved ones on the stack, and all memory beside the stack and the library's. -/
structure Kept (own : Own) (s : State) (w : StateSnap) : Prop where
  saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  fp : Saved.Spill w.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29]
  lr : Saved.Spill w.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30]
  x19 : Saved.Spill w.V (low s + BitVec.ofNat 64 32) 8 s.regs.gpr[19]
  far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4656 s q → w.V q = memory s q

theorem Kept.same {w z : StateSnap} (k : Kept own s w) (regs : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → z.g[j] = w.g[j]) (view : z.V = w.V) : Kept own s z :=
  ⟨fun j hj lo hi => (regs j hj lo hi).trans (k.saved j hj lo hi), by rw [view]; exact k.fp, by rw [view]; exact k.lr, by rw [view]; exact k.x19, by rw [view]; exact k.far⟩

/-- No slot of the two frames lies in a block of the library's memory. -/
theorem slot_off {p : BitVec 64} {n : Nat} (clear : ∀ q, Library.Stack 4656 s q → ¬ own.whole q) (inside : ∀ q, Claim.bytes p n q → own.whole q) {j : Nat} (fit : j + 8 ≤ 48) :
    ∀ i < 8, ¬ Claim.bytes p n (low s + BitVec.ofNat 64 j + BitVec.ofNat 64 i) := fun i hi b =>
  clear _ (Library.frame_stack (F := 48) (room := 4608) ⟨j + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩) (inside _ b)

theorem Kept.store {w z : StateSnap} {p e : BitVec 64} {n k : Nat} {f : Nat → BitVec 8} (o : Kept own s w) (clear : ∀ q, Library.Stack 4656 s q → ¬ own.whole q)
    (inside : ∀ q, Claim.bytes p n q → own.whole q) (h : e = p + BitVec.ofNat 64 k) (fit : k + 8 ≤ n)
    (regs : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → z.g[j] = w.g[j]) (view : z.V = patch w.V e 8 f) : Kept own s z := by
  refine ⟨fun j hj lo hi => (regs j hj lo hi).trans (o.saved j hj lo hi), ?_, ?_, ?_, ?_⟩ <;> rw [view]
  · exact spill_off h fit (slot_off clear inside (by decide)) o.fp
  · exact spill_off h fit (slot_off clear inside (by decide)) o.lr
  · exact spill_off h fit (slot_off clear inside (by decide)) o.x19
  · exact fun q lo has no stk => (off_patch h fit fun b => no (inside q b)).trans (o.far q lo has no stk)

theorem stack_scope (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (low s) 48) p n a) : CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  exact .inl ⟨⟨⟨true, below s 4656, 4656⟩, List.mem_append_left _ List.mem_cons_self, Library.frame_stack (s := s) (F := 48) (room := 4608) (span.covers i hi)⟩, nofun⟩

abbrev Goal (E : Env) (s : State) (m : header.Held) (own : Own) (h : History) (t : State) : Prop :=
  (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧
    ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
      header.Holds 0 s own m 4656 (header.allAreas 0 s () 4656 m ++ header.errnoArea own) [] h t e

/-- The `ret` of `node_new`, for both answers. -/
theorem leave {origin : State} {h : History} {e : StateSnap} (l : LoadedN plan E) (good : E.Safe) (det : CodeDet E.code)
    (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (regs : ∀ j (hj : j < 31), 19 ≤ j → e.g[j] = s.regs.gpr[j]) (spEnd : e.sp = s.regs.SP_EL0)
    (far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4656 s q → e.V q = memory s q)
    (res : BitVec 64) (fresh : List Fresh) (resEq : e.g[0] = res)
    (valOk : value (header.seen s (header.replies own h)) m (.returns ⟨res, (), nothing, fresh⟩))
    (tellsOk : ∀ t : State, Walks (seeReset origin) (seeReset t) → (∀ q, KitMem.Untagged q → memory t q = e.V q) → ∀ V : Bytes, (∀ q, KitMem.Untagged q → V q = e.V q) → header.Tells [] h t V fresh []) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (atN 10) e := by
  let V : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (e.V q) (memory s q)
  have inV : ∀ q, KitMem.Untagged q → V q = e.V q := fun q lo => by simp only [V, ite_eq_left lo]
  have outV : ∀ q, ¬ KitMem.Untagged q → V q = memory s q := fun q hi => by simp only [V, ite_eq_right hi]
  refine HeapRest.finish good det (Layout.checkedRet l (i := 10) (by decide +kernel)) low_ ((regs 30 (by decide) (by decide)).trans link) ?_
  intro t stop floats stays snap
  refine ⟨nofun, fun _ => follows_none rfl .., _, valOk, fun _ => ⟨stop, floats⟩, e.g, V, tellsOk t snap.1 snap.2.2.2.2 V inV, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · exact ⟨stays.trans (.ofWalks snap.1), snap.2.1, snap.2.2.1.trans spEnd, trivial, fun q lo => (snap.2.2.2.2 q lo).trans (inV q lo).symm⟩
  · exact fun j hj ge _ => regs j hj (by have : (18 : Nat) ≤ j := ge; omega)
  · show reg 64 e.g 0 = res
    simp only [reg]
    exact resEq
  · intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [inV q lo]
      exact far q lo has (fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb) (fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk)
    · exact outV q lo
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- What holds behind the call of malloc, still inside `fresh`: `back29` and the place behind the BL lie in the helper's frame. -/
structure Inside (own : Own) (s : State) (back29 : BitVec 64) (w : StateSnap) : Prop extends Kept own s w where
  sp : w.sp = low s + BitVec.ofNat 64 0
  value : w.g[19] = OpenDoor.node_new.given s
  fp' : Saved.Spill w.V (low s + BitVec.ofNat 64 0) 8 back29
  lr' : Saved.Spill w.V (low s + BitVec.ofNat 64 8) 8 (atN 6)

/-- malloc answered NULL: back through both functions. -/
theorem way_null {origin : State} {h : History} {w : StateSnap} {x29 : BitVec 64}
    (l : LoadedN plan E) (lf : LoadedF plan E) (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own))
    (clear : ∀ q, Library.Stack 4656 s q → ¬ own.whole q) (grant : ByteBudget E s (low s) 48) (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (i : Inside own s x29 w) (zero : w.g[0] = 0#64) (none_ : header.news h = []) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (atF 3) w := by
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 48) (room := 4608) b)) ?_
  intro grant'
  have acc := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) i.sp
  refine HeapRest.path far_ (OpenDoor.fresh.Steps.fresh.path1.body (img := OpenDoor.fresh.image) lf good det origin _ w x29 (atN 6)
    ((CompareValue.cbzX (g := w.g) (r := 0#5) (v := 0#64) (by decide) zero).trans (by decide))
    (stack_scope h acc.1) (FrameSlots.aligned grant' 0 (by decide) i.sp) (FrameSlots.readPair grant' (by decide) i.sp i.fp' i.lr')) ?_
  let z : StateSnap := OpenDoor.fresh.Steps.fresh.path1.out OpenDoor.fresh.image w x29 (atN 6)
  have regsZ : ∀ j (hj : j < 31), j < 29 → z.g[j] = w.g[j] := by
    intro j hj lt
    change ((w.g.setIfInBounds 29 _).setIfInBounds 30 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have lrZ : z.g[30] = atN 6 := by
    change ((w.g.setIfInBounds 29 _).setIfInBounds 30 _)[30] = _
    rw [Vector.getElem_setIfInBounds_self]
  have keptZ : Kept own s z := i.toKept.same (fun j hj _ hi => regsZ j hj hi) rfl
  have spZ : z.sp = low s + BitVec.ofNat 64 16 := FrameSlots.move i.sp (by decide +kernel)
  refine heapRest_own_ret (target := atN 6) (far_.away (lf.planAt 6 (by decide))) good det (Layout.checkedRet lf (i := 6) (by decide +kernel)) ⟨_, l.code 6 (by decide)⟩ lrZ ?_
  have loc8 : baseOf z.g z.sp 31 + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 32 := FrameSlots.move spZ (by decide +kernel)
  have a8 := FrameSlots.grantAt grant' 32 8 8 (by decide) (by decide) (by decide) loc8
  have a9 := FrameSlots.grantAt grant' 16 16 8 (by decide) (by decide) (by decide) spZ
  refine HeapRest.path far_ (Steps.node_new.path1.body (img := image) l good det origin _ z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
    ((CompareValue.cbzX (g := z.g) (r := 0#5) (v := 0#64) (by decide) ((regsZ 0 (by decide) (by decide)).trans zero)).trans (by decide))
    (stack_scope h a8.1) (FrameSlots.readWord grant' (by decide) loc8 keptZ.x19) (FrameSlots.aligned grant' 1 (by decide) spZ)
    (stack_scope h a9.1) (FrameSlots.aligned grant' 1 (by decide) spZ) (FrameSlots.readPair grant' (by decide) spZ keptZ.fp keptZ.lr)) ?_
  let e : StateSnap := Steps.node_new.path1.out image z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
  have g : e.g = ((z.g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    unfold e Steps.node_new.path1.out Steps.node_new.path1.after9 Steps.node_new.path1.after8
    rw [Transfer.loadX]
    rfl
  refine leave l good det low_ link (e := e) ?_ ((FrameSlots.move (m := 48) spZ (by decide +kernel)).trans (FrameSlots.top _ _).symm) keptZ.far 0#64 [] ?_ (.inl rfl) ?_
  · intro j hj lo
    rw [g]
    by_cases h30 : j = 30
    · subst h30; simp
    by_cases h29 : j = 29
    · subst h29; simp
    by_cases h19 : j = 19
    · subst h19; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact keptZ.saved j hj (by omega) (by omega)
  · rw [g]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (regsZ 0 (by decide) (by decide)).trans zero
  · intro t _ _ V _
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    exact ⟨by rw [none_]; exact .refl _, .refl _, nofun⟩

/-- malloc gave a block: `fresh` clears the first word, `node_new` writes the second. -/
theorem way_block {origin : State} {h : History} {w : StateSnap} {x29 p : BitVec 64}
    (l : LoadedN plan E) (lf : LoadedF plan E) (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own))
    (clear : ∀ q, Library.Stack 4656 s q → ¬ own.whole q) (grant : ByteBudget E s (low s) 48) (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (i : Inside own s x29 w) (x0 : w.g[0] = p) (some_ : p ≠ 0#64) (al : p.toNat % 16 = 0) (u : Usable origin p 16)
    (inside : ∀ q, Claim.bytes p 16 q → own.whole q) (reach : ∀ q, Claim.bytes p 16 q → KitMem.TagClosed E.writes q) (one : header.news h = [(p, 16)]) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (atF 3) w := by
  have inTouch : ∀ q, Claim.bytes p 16 q → touch s m h q := fun q b => .inr ⟨(p, 16), by rw [Header.mine, one]; exact List.mem_cons_self .., b⟩
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 48) (room := 4608) b)) ?_
  intro grant'
  have acc := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) i.sp
  -- str xzr, [x0]
  have loc4 : baseOf w.g w.sp 0 + BitVec.ofInt 64 0 = p + BitVec.ofNat 64 0 := congrArg (· + BitVec.ofNat 64 0) x0
  have a4 := block_store (P := touch s m h) u reach (by omega) (k := 0) (by decide) (by decide) loc4 inTouch
  have view4 : (OpenDoor.fresh.Steps.fresh.path2.after4 OpenDoor.fresh.image w).V = wordAt w.V (baseOf w.g w.sp 0 + BitVec.ofInt 64 0) w.g 31 := rfl
  refine HeapRest.path far_ (OpenDoor.fresh.Steps.fresh.path2.body (img := OpenDoor.fresh.image) lf good det origin _ w x29 (atN 6)
    ((CompareValue.cbzX (g := w.g) (r := 0#5) (v := p) (by decide) x0).trans (decide_eq_false some_)) a4.1 a4.2
    (stack_scope h acc.1) (FrameSlots.aligned grant' 0 (by decide) i.sp)
    (FrameSlots.readPair grant' (by decide) i.sp (by rw [view4]; exact spill_off loc4 (by decide) (slot_off clear inside (by decide)) i.fp') (by rw [view4]; exact spill_off loc4 (by decide) (slot_off clear inside (by decide)) i.lr'))) ?_
  let z : StateSnap := OpenDoor.fresh.Steps.fresh.path2.out OpenDoor.fresh.image w x29 (atN 6)
  have regsZ : ∀ j (hj : j < 31), j < 29 → z.g[j] = w.g[j] := by
    intro j hj lt
    change ((w.g.setIfInBounds 29 _).setIfInBounds 30 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have lrZ : z.g[30] = atN 6 := by
    change ((w.g.setIfInBounds 29 _).setIfInBounds 30 _)[30] = _
    rw [Vector.getElem_setIfInBounds_self]
  have keptZ : Kept own s z := i.toKept.store clear inside loc4 (by decide) (fun j hj _ hi => regsZ j hj hi) view4
  have next : Saved.Spill z.V (p + BitVec.ofNat 64 0) 8 0#64 := FrameSlots.storeWord (V := w.V) (g := w.g) (r := 31#5) (x := 0#64) (by rfl) loc4
  have spZ : z.sp = low s + BitVec.ofNat 64 16 := FrameSlots.move i.sp (by decide +kernel)
  have z0 : z.g[0] = p := (regsZ 0 (by decide) (by decide)).trans x0
  refine heapRest_own_ret (target := atN 6) (far_.away (lf.planAt 6 (by decide))) good det (Layout.checkedRet lf (i := 6) (by decide +kernel)) ⟨_, l.code 6 (by decide)⟩ lrZ ?_
  -- str x19, [x0, #8]
  have loc7 : baseOf z.g z.sp 0 + BitVec.ofInt 64 8 = p + BitVec.ofNat 64 8 := congrArg (· + BitVec.ofNat 64 8) z0
  have a7 := block_store (P := touch s m h) u reach (by omega) (k := 8) (by decide) (by decide) loc7 inTouch
  have loc8 : baseOf z.g z.sp 31 + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 32 := FrameSlots.move spZ (by decide +kernel)
  have a8 := FrameSlots.grantAt grant' 32 8 8 (by decide) (by decide) (by decide) loc8
  have a9 := FrameSlots.grantAt grant' 16 16 8 (by decide) (by decide) (by decide) spZ
  let y : StateSnap := Steps.node_new.path2.after7 image z
  have viewY : y.V = wordAt z.V (baseOf z.g z.sp 0 + BitVec.ofInt 64 8) z.g 19 := rfl
  have keptY : Kept own s y := keptZ.store clear inside loc7 (by decide) (fun _ _ _ _ => rfl) viewY
  have next' : Saved.Spill y.V (p + BitVec.ofNat 64 0) 8 0#64 := by rw [viewY]; exact FrameSlots.carry next (.inl (by decide)) (by decide) loc7 _
  have val : Saved.Spill y.V (p + BitVec.ofNat 64 8) 8 (OpenDoor.node_new.given s) :=
    FrameSlots.storeWord (V := z.V) (g := z.g) (r := 19#5) ((Versions.storeReg z.g 19 (by decide)).trans ((regsZ 19 (by decide) (by decide)).trans i.value)) loc7
  refine HeapRest.path far_ (Steps.node_new.path2.body (img := image) l good det origin _ z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
    ((CompareValue.cbzX (g := z.g) (r := 0#5) (v := p) (by decide) z0).trans (decide_eq_false some_)) a7.1 a7.2
    (stack_scope h a8.1) (FrameSlots.readWord grant' (by decide) loc8 keptY.x19) (FrameSlots.aligned grant' 1 (by decide) spZ)
    (stack_scope h a9.1) (FrameSlots.aligned grant' 1 (by decide) spZ) (FrameSlots.readPair grant' (by decide) spZ keptY.fp keptY.lr)) ?_
  let e : StateSnap := Steps.node_new.path2.out image z s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
  have g : e.g = ((z.g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    unfold e Steps.node_new.path2.out Steps.node_new.path2.after9 Steps.node_new.path2.after8
    rw [Transfer.loadX]
    rfl
  refine leave l good det low_ link (e := e) ?_ ((FrameSlots.move (m := 48) spZ (by decide +kernel)).trans (FrameSlots.top _ _).symm) keptY.far p [⟨p, (node (OpenDoor.node_new.given s)).map some⟩] ?_
    (.inr ⟨p, some_, al, rfl⟩) ?_
  · intro j hj lo
    rw [g]
    by_cases h30 : j = 30
    · subst h30; simp
    by_cases h29 : j = 29
    · subst h29; simp
    by_cases h19 : j = 19
    · subst h19; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact keptZ.saved j hj (by omega) (by omega)
  · rw [g]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact z0
  · intro t walk mem V same
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    have low16 : ∀ i < 16, KitMem.Untagged (p + BitVec.ofNat 64 i) := fun i hi => heap_low u.read.low hi
    have bytes := node_bytes next' val
    refine ⟨by rw [one]; simp [node], .refl _, ?_⟩
    intro f mf
    obtain rfl := List.mem_singleton.mp mf
    refine ⟨?_, ?_⟩
    · show Usable t p ((node (OpenDoor.node_new.given s)).map some).length
      rw [node_length]
      refine Walks.usable walk u fun i hi => ?_
      obtain ⟨b, hb⟩ : ∃ b, ((node (OpenDoor.node_new.given s)).map some)[i]? = some (some b) := by
        have lt : i < (node (OpenDoor.node_new.given s)).length := by have := node_length (OpenDoor.node_new.given s); rw [List.length_map] at this; omega
        exact ⟨(node (OpenDoor.node_new.given s))[i], by rw [List.getElem?_map, List.getElem?_eq_getElem lt]; rfl⟩
      rw [mem _ (low16 i hi)]
      exact Option.isSome_iff_exists.mpr ⟨b, bytes i b hb⟩
    · intro i b hb
      have hi : i < 16 := by have := (List.getElem?_eq_some_iff.mp hb).1; rwa [node_length] at this
      exact (same _ (low16 i hi)).trans (bytes i b hb)

/-- Where `node_new` stores its pair, and x19. -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = low s + BitVec.ofNat 64 16 := FrameSlots.move (FrameSlots.top _ 48) (by decide +kernel)
theorem loc2 (s : State) : baseOf (Steps.node_new.path0.after1 image (initial s)).g (Steps.node_new.path0.after1 image (initial s)).sp 31 + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 32 :=
  FrameSlots.move (loc0 s) (by decide +kernel)
/-- The first five instructions of `node_new`, from every start. -/
theorem begun (s : State) :
    let a := Steps.node_new.path0.out image (initial s)
    a.sp = low s + BitVec.ofNat 64 16 ∧ (∀ j (hj : j < 31), 20 ≤ j → j < 29 → a.g[j] = s.regs.gpr[j]) ∧ a.g[0] = 16#64 ∧ a.g[19] = OpenDoor.node_new.given s ∧
      Versions.Effect (memory s) a.V (low s) 48 ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29] ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30] ∧
      Saved.Spill a.V (low s + BitVec.ofNat 64 32) 8 s.regs.gpr[19] := by
  let a1 : StateSnap := Steps.node_new.path0.after1 image (initial s)
  intro a
  have regs1 : ∀ j (hj : j < 31), j ≠ 29 → a1.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have gA : a.g = (a1.g.setIfInBounds 19 a1.g[0]).setIfInBounds 0 16#64 := by
    unfold a Steps.node_new.path0.out Steps.node_new.path0.after4 Steps.node_new.path0.after3
    rw [Transfer.copyX _ _ _ (by decide), sixteen]
    rfl
  have a_0 : a.g[0] = 16#64 := by rw [gA]; simp
  have a_19 : a.g[19] = OpenDoor.node_new.given s := by
    rw [gA]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    exact regs1 0 (by decide) (by decide)
  have regsA : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj lo hi
    rw [gA]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact regs1 j hj (by omega)
  have spA : a.sp = low s + BitVec.ofNat 64 16 := loc0 s
  have two : Saved.Spill a1.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29] ∧ Saved.Spill a1.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30] :=
    FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) (loc0 s)
  have view1 : a1.V = pairAt (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) (initial s).g := rfl
  have viewA : a.V = wordAt a1.V (baseOf a1.g a1.sp 31 + BitVec.ofInt 64 16) a1.g 19 := rfl
  have eff1 : Versions.Effect (memory s) a1.V (low s) 48 := by rw [view1]; exact FrameSlots.effect (V := memory s) (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
  have effA : Versions.Effect (memory s) a.V (low s) 48 := by rw [viewA]; exact FrameSlots.effect eff1 (by decide) (by decide) (loc2 s) _
  have fpA : Saved.Spill a.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29] := by rw [viewA]; exact FrameSlots.carry two.1 (.inl (by decide)) (by decide) (loc2 s) _
  have lrA : Saved.Spill a.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30] := by rw [viewA]; exact FrameSlots.carry two.2 (.inl (by decide)) (by decide) (loc2 s) _
  have x19A : Saved.Spill a.V (low s + BitVec.ofNat 64 32) 8 s.regs.gpr[19] :=
    FrameSlots.storeWord (V := a1.V) ((Versions.storeReg a1.g 19 (by decide)).trans (regs1 19 (by decide) (by decide))) (loc2 s)
  exact ⟨spA, regsA, a_0, a_19, effA, fpA, lrA, x19A⟩

/-- `fresh` stores its pair 16 bytes further down. -/
theorem fresh_low {b : StateSnap} (sp : b.sp = low s + BitVec.ofNat 64 16) : b.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low s + BitVec.ofNat 64 0 :=
  FrameSlots.move sp (by decide +kernel)
/-- The first two instructions of `fresh`, called by `node_new` from the state `a`. -/
theorem entered {a : StateSnap} (spA : a.sp = low s + BitVec.ofNat 64 16) (regsA : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → a.g[j] = s.regs.gpr[j])
    (a_0 : a.g[0] = 16#64) (a_19 : a.g[19] = OpenDoor.node_new.given s) (effA : Versions.Effect (memory s) a.V (low s) 48)
    (fpA : Saved.Spill a.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29]) (lrA : Saved.Spill a.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30]) (x19A : Saved.Spill a.V (low s + BitVec.ofNat 64 32) 8 s.regs.gpr[19]) :
    Inside own s (Return.link (atN 5) a).g[29] (OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image (Return.link (atN 5) a)) ∧
      (OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image (Return.link (atN 5) a)).g[0] = 16#64 := by
  have regsB : ∀ j (hj : j < 31), j ≠ 30 → (Return.link (atN 5) a).g[j] = a.g[j] := fun j hj ne => Return.link_arg (atN 5) a ⟨j, hj⟩ ne
  have lrB : (Return.link (atN 5) a).g[30] = atN 6 := (Return.link_lr (atN 5) a).trans (by decide +kernel)
  have locF := fresh_low (b := Return.link (atN 5) a) spA
  have viewB : (Return.link (atN 5) a).V = a.V := rfl
  generalize Return.link (atN 5) a = b at regsB lrB locF viewB ⊢
  have regsC : ∀ j (hj : j < 31), j ≠ 29 → (OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image b).g[j] = b.g[j] := by
    intro j hj ne
    change (b.g.setIfInBounds 29 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have viewC : (OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image b).V = pairAt b.V (b.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) b.g := rfl
  have spC : (OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image b).sp = b.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ := rfl
  generalize OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image b = c at regsC viewC spC ⊢
  rw [viewB] at viewC
  have pairC : Saved.Spill c.V (low s + BitVec.ofNat 64 0) 8 b.g[29] ∧ Saved.Spill c.V (low s + BitVec.ofNat 64 8) 8 b.g[30] := by
    rw [viewC]; exact FrameSlots.storePair (V := a.V) (Versions.storeReg b.g 29 (by decide)) (Versions.storeReg b.g 30 (by decide)) locF
  have effC : Versions.Effect (memory s) c.V (low s) 48 := by rw [viewC]; exact FrameSlots.effect effA (by decide) (by decide) locF _
  refine ⟨?_, (regsC 0 (by decide) (by decide)).trans ((regsB 0 (by decide) (by decide)).trans a_0)⟩
  exact
    { saved := fun j hj lo hi => (regsC j hj (by omega)).trans ((regsB j hj (by omega)).trans (regsA j hj lo hi))
      fp := by rw [viewC]; exact FrameSlots.carry fpA (.inr (by decide)) (by decide) locF _
      lr := by rw [viewC]; exact FrameSlots.carry lrA (.inr (by decide)) (by decide) locF _
      x19 := by rw [viewC]; exact FrameSlots.carry x19A (.inr (by decide)) (by decide) locF _
      far := fun q _ _ _ => Library.outside_frame (room := 4608) effC q
      sp := spC.trans locF
      value := (regsC 19 (by decide) (by decide)).trans ((regsB 19 (by decide) (by decide)).trans a_19)
      fp' := pairC.1
      lr' := by rw [← lrB]; exact pairC.2 }

theorem works : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 4656) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  obtain ⟨l, lf⟩ := loaded
  obtain ⟨_, ⟨askMalloc, _⟩, _, _, _, lent, _, library, away, init⟩ := prem
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E [] := heap
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (header.allAreas 0 s () 4656 m) := away rfl
  have clear : ∀ q, Library.Stack 4656 s q → ¬ own.whole q := fun q hit => awayFrom _ List.mem_cons_self q hit
  have stack : StackGiven (48 + 4608) E s := lent (show (4656 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have far_ := noFar (own := own) (s := s) only
  obtain ⟨thereMalloc, _, callMalloc⟩ := askMalloc (show (0x10006ab0 : BitVec 64) ≠ 0#64 by decide)
  intro n ours all _ low_ link
  -- node_new: stp x29, x30, [sp, #-32]!; mov x29, sp; str x19, [sp, #16]; mov x19, x0; mov x0, #16
  have acc0 := FrameSlots.grantAt grant 16 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have acc2 := FrameSlots.grantAt grant 32 8 8 (by decide) (by decide) (by decide) (loc2 s)
  refine HeapRest.start (own := own) (scope := touch s m) (fars := calls s own) start (startSnap s) ?_
  refine HeapRest.path far_ (Steps.node_new.path0.body (img := image) l good det s _ (initial s)
    (stack_scope [] acc0.1) (FrameSlots.aligned grant 3 (by decide) (FrameSlots.top _ 48)) acc0.2 (stack_scope [] acc2.1) acc2.2 (FrameSlots.aligned grant 1 (by decide) (loc0 s))) ?_
  obtain ⟨spA, regsA, a_0, a_19, effA, fpA, lrA, x19A⟩ := begun s
  generalize Steps.node_new.path0.out image (initial s) = a at spA regsA a_0 a_19 effA fpA lrA x19A ⊢
  -- OWN CALL: bl fresh
  refine heapRest_own_bl (target := atF 0) (far_.away (l.planAt 5 (by decide))) good det (Layout.checkedCall l lf good (by decide +kernel) (by decide)).1 ?_
  have spB : (Return.link (atN 5) a).sp = low s + BitVec.ofNat 64 16 := spA
  have accF := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (fresh_low spB)
  refine HeapRest.path far_ (OpenDoor.fresh.Steps.fresh.path0.body (img := OpenDoor.fresh.image) lf good det s _ (Return.link (atN 5) a)
    (stack_scope [] accF.1) (FrameSlots.aligned grant 1 (by decide) spB) accF.2) ?_
  obtain ⟨insideC, c_0⟩ := entered (own := own) spA regsA a_0 a_19 effA fpA lrA x19A
  generalize OpenDoor.fresh.Steps.fresh.path0.out OpenDoor.fresh.image (Return.link (atN 5) a) = c at insideC c_0 ⊢
  generalize (Return.link (atN 5) a).g[29] = back29 at insideC
  have spC : c.sp = s.regs.SP_EL0 - BitVec.ofNat 64 48 := insideC.sp.trans (BitVec.add_zero _)
  -- bl malloc, FROM INSIDE THE HELPER
  have siteM := Library.Site.of (library := targets) (target := 0x10006ab0) (i := 2) lf good (by decide +kernel) thereMalloc (by decide) stack spC (by decide) (by decide) (by decide)
  have behind : ∀ w, AfterHeap 4608 c (own.bytes []) w → Inside own s back29 w := by
    intro w after
    have clear' : ∀ q, own.bytes [] q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 48 s q := fun q ch inside => clear q (Library.frame_stack (F := 48) (room := 4608) inside) (st.within q ch)
    exact
      { saved := fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (insideC.saved j hj lo hi)
        fp := after.slot spC grant (by decide) clear' (by decide) insideC.fp
        lr := after.slot spC grant (by decide) clear' (by decide) insideC.lr
        x19 := after.slot spC grant (by decide) clear' (by decide) insideC.x19
        far := after.far (F := 48) spC st.within insideC.far
        sp := after.sp.trans insideC.sp
        value := (after.saved 19 (by decide) (by decide) (by decide)).trans insideC.value
        fp' := after.slot spC grant (by decide) clear' (by decide) insideC.fp'
        lr' := after.slot spC grant (by decide) clear' (by decide) insideC.lr' }
  refine HeapRest.malloc (k := 0) (distance := 0x10006ab0) (f := malloc.far 0 own s) (c := malloc.contract () header.caller 0 own []) good det siteM rfl rfl rfl rfl rfl
    (by change atF 2 ∈ [0 + BitVec.ofNat 64 0x10000878]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 48) spC lq)) heap.tidy st.within (Says.IsWith.ofAssumption (a := malloc) () header.caller 0 own [])
    (fun v came owed c ch => by
      have here : OpenDoor.fresh.Steps.fresh.site OpenDoor.fresh.image 2 = 0 + BitVec.ofNat 64 0x10000878 := by decide +kernel
      rw [here] at came
      let b := callMalloc .call 0x10000878 (by decide) [] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    c_0 ?_ ?_
  · intro v d r w _ w0 retZero _ after _
    rw [show OpenDoor.fresh.Steps.fresh.site OpenDoor.fresh.image 2 + 4#64 = OpenDoor.fresh.Steps.fresh.site OpenDoor.fresh.image 3 by decide +kernel]
    refine way_null l lf good det far_ clear grant low_ link (behind w after) w0 ?_
    simp [Header.news, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, retZero]
  · intro v d r w k av w0 new after _
    rw [show OpenDoor.fresh.Steps.fresh.site OpenDoor.fresh.image 2 + 4#64 = OpenDoor.fresh.Steps.fresh.site OpenDoor.fresh.image 3 by decide +kernel]
    rw [show (16#64).toNat = 16 from rfl] at new
    have inside : ∀ q, Claim.bytes (arg 64 d 0) 16 q → own.whole q := fun q b => st.within q (new.outOf q (heap_prefix new.size.1 b))
    refine way_block l lf good det far_ clear grant low_ link (behind w after) w0 new.some (new.aligned 16 (by decide) (Nat.le_refl _)) new.usable inside (fun q b => heap.reach q (inside q b)) ?_
    have size : Size.of v (.reg 0) = 16 := by show (arg 64 v 0).toNat = 16; rw [av]; rfl
    simp [Header.news, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, show arg 64 d 0 ≠ 0#64 from new.some, size]

end OpenDoor.node_new
end
