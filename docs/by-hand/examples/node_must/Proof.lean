/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.node_must
import OpenDoor.node_must.Paths
import CertiFFI.Card.Entry.CallSafety.JointMayEnd
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import CertiFFI.Card.Entry.CallSafety.FrameSlots
/-! WHAT IT DOES NOT SAY: when the program ends. `xmalloc` may end it instead of coming back (`mayEnd` in the statement); then nothing is said of what follows.
Our own example: a caller that doesn't test for NULL, and needn't.
  struct node *node_must(unsigned long value) { struct node *p = xmalloc(sizeof *p); p->next = NULL; p->value = value; return p; }
CONDITIONAL on `xmalloc`: an allocator of the program's own, assumed, not proved. -/
noncomputable section
namespace OpenDoor.node_must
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


/-- The only call, at 0x10000904. x0 is the number of bytes. `true` at the end: it never answers NULL, and it MAY END THE PROGRAM instead of coming back. 4672 bytes of stack are the author's number: 4608 for the `malloc` in it, as in the other examples, and 64 for itself. A smaller number assumes more. -/
def xmalloc : Assumption := { entry := .at_ 0x100008b0, room := 4672, calls := [0x10000904], outside := .system (.gives (.reg 0) (.every 16)), says := .library (.allocator (.gives (.reg 0) (.every 16)) false true) }
/-- x0 is a number. -/
abbrev header : Header := { code := fun _ => code, assumed := [xmalloc], free18 := true, kept := 18, answer := .bits 0 0 64 }
/-- The node, lowest byte first: `next` is NULL, then `value`. -/
def node (value : BitVec 64) : List (BitVec 8) := List.replicate 8 0 ++ (List.range 8).map fun i => value.extractLsb' (8 * i) 8
def nothing : header.Left := ⟨(), (), (), (), (), ()⟩
/-- The address of ONE new block that is ours: 16 bytes, aligned to 16, `next` = NULL, `value` = the argument. The caller must free it. NULL is no answer. -/
def value (x : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  ∃ p : BitVec 64, p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ e = .returns ⟨p, (), nothing, [⟨p, (node (x.x 0)).map some⟩]⟩
/-- 32 bytes of our own frame, 4672 for xmalloc. -/
theorem header_sound : header.sound 4704 = true := by decide +kernel

variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
abbrev given (s : State) : BitVec 64 := arg 64 s 0
abbrev calls (s : State) (own : Own) := [xmalloc.far 0 own s]
abbrev touch (s : State) (m : header.Held) := header.scope (header.allAreas 0 s () 4704 m ++ []) []
abbrev low (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev targets : List (BitVec 64) := [0x100008b0]
abbrev atN (i : Nat) : BitVec 64 := Steps.node_must.site image i
abbrev LoadedN (plan : AccessPlan) (E : Env) := Steps.node_must.Loaded image plan E

theorem noFar (only : OnlyThese plan [code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  have outside : ∀ c ∈ [code], ∀ i < c.text.count, 0x100008b0#64 ≠ Layout.pc c.pc c.text i := by
    intro c mc
    obtain rfl := List.mem_singleton.mp mc
    decide +kernel
  obtain rfl := List.mem_singleton.mp mf
  exact outside c mc i hi e

/-! ## A new block of 16 bytes -/
/-- Both words of it may be written with one `stp`. -/
theorem block_pair {t : State} {p e : BitVec 64} {P : BitVec 64 → Prop} (u : Usable t p 16) (reach : ∀ q, Claim.bytes p 16 q → KitMem.TagClosed E.writes q)
    (al : p.toNat % 16 = 0) (h : e = p + BitVec.ofNat 64 0) (inP : ∀ q, Claim.bytes p 16 q → P q) :
    CertiFFI.Card.Interrupt.SpanAt P e 16 8 ∧ WriteNormalOK E t e 16 := by
  obtain rfl : e = p := h.trans (BitVec.add_zero p)
  have lowp := u.read.low
  refine ⟨⟨by omega, by omega, fun i hi => inP _ ⟨i, hi, rfl⟩⟩, ⟨⟨StoreAccess.ofBytes (by omega) fun j hj => u.write _ hj, ?_⟩, fun j hj => u.read.normal _ hj⟩⟩
  rintro q ⟨j, hj, tag⟩
  obtain ⟨y, hy, eq⟩ := reach _ ⟨j, hj, rfl⟩
  exact ⟨y, hy, tag.trans eq⟩

/-- The store changes nothing outside the block. -/
theorem off_pair {V : Bytes} {p e q : BitVec 64} {f : Nat → BitVec 8} (h : e = p + BitVec.ofNat 64 0) (no : ¬ Claim.bytes p 16 q) : patch V e 16 f q = V q := by
  obtain rfl : e = p := h.trans (BitVec.add_zero p)
  unfold patch
  rw [ite_eq_right]
  intro lt
  refine no ⟨(q - e).toNat, lt, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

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

/-- The view after a pair of registers is stored, and after one. -/
abbrev pairAt (V : Bytes) (e : BitVec 64) (g : Vector (BitVec 64) 31) (r t : BitVec 5) : Bytes :=
  patch V e 16 (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 r (KitL1.onGpr g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 t (KitL1.onGpr g))).extractLsb' (8 * j) 8)
abbrev wordAt (V : Bytes) (e : BitVec 64) (g : Vector (BitVec 64) 31) (r : BitVec 5) : Bytes :=
  patch V e 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 r (KitL1.onGpr g))).extractLsb' (8 * j) 8)

theorem sixteen (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) g = 16#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 16#64
  decide +kernel

/-! ## What stays as it was -/
/-- From the first store on: our place on the stack, the registers x20 to x28, the three saved ones, `value` in x19, and all memory beside the stack and the library's. -/
structure Kept (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = low s + BitVec.ofNat 64 0
  saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  value : w.g[19] = OpenDoor.node_must.given s
  fp : Saved.Spill w.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill w.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill w.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4704 s q → w.V q = memory s q

/-- No slot of the frame lies in a block of the library's memory. -/
theorem slot_off {p : BitVec 64} {n : Nat} (clear : ∀ q, Library.Stack 4704 s q → ¬ own.whole q) (inside : ∀ q, Claim.bytes p n q → own.whole q) {j : Nat} (fit : j + 8 ≤ 32) :
    ∀ i < 8, ¬ Claim.bytes p n (low s + BitVec.ofNat 64 j + BitVec.ofNat 64 i) := fun i hi b =>
  clear _ (Library.frame_stack (F := 32) (room := 4672) ⟨j + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩) (inside _ b)

theorem stack_scope (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (low s) 32) p n a) : CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  exact .inl ⟨⟨⟨true, below s 4704, 4704⟩, List.mem_append_left _ List.mem_cons_self, Library.frame_stack (s := s) (F := 32) (room := 4672) (span.covers i hi)⟩, nofun⟩

abbrev Goal (E : Env) (s : State) (m : header.Held) (own : Own) (h : History) (t : State) : Prop :=
  (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧
    ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
      header.Holds 0 s own m 4704 (header.allAreas 0 s () 4704 m ++ header.errnoArea own) [] h t e

/-- The `ret` of `node_must`. -/
theorem leave {origin : State} {h : History} {e : StateSnap} (l : LoadedN plan E) (good : E.Safe) (det : CodeDet E.code)
    (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (regs : ∀ j (hj : j < 31), 19 ≤ j → e.g[j] = s.regs.gpr[j]) (spEnd : e.sp = s.regs.SP_EL0)
    (far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4704 s q → e.V q = memory s q)
    (res : BitVec 64) (fresh : List Fresh) (resEq : e.g[0] = res)
    (valOk : value (header.seen s (header.replies own h)) m (.returns ⟨res, (), nothing, fresh⟩))
    (tellsOk : ∀ t : State, Walks (seeReset origin) (seeReset t) → (∀ q, KitMem.Untagged q → memory t q = e.V q) → ∀ V : Bytes, (∀ q, KitMem.Untagged q → V q = e.V q) → header.Tells [] h t V fresh []) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (atN 9) e := by
  let V : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (e.V q) (memory s q)
  have inV : ∀ q, KitMem.Untagged q → V q = e.V q := fun q lo => by simp only [V, ite_eq_left lo]
  have outV : ∀ q, ¬ KitMem.Untagged q → V q = memory s q := fun q hi => by simp only [V, ite_eq_right hi]
  refine HeapRest.finish good det (Layout.checkedRet l (i := 9) (by decide +kernel)) low_ ((regs 30 (by decide) (by decide)).trans link) ?_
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

/-- xmalloc came back, so there is a block: `stp xzr, x19, [x0]` writes both words, and the function returns. -/
theorem way_block {origin : State} {h : History} {w : StateSnap} {p : BitVec 64}
    (l : LoadedN plan E) (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own))
    (clear : ∀ q, Library.Stack 4704 s q → ¬ own.whole q) (grant : ByteBudget E s (low s) 32) (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (k : Kept own s w) (x0 : w.g[0] = p) (some_ : p ≠ 0#64) (al : p.toNat % 16 = 0) (u : Usable origin p 16)
    (inside : ∀ q, Claim.bytes p 16 q → own.whole q) (reach : ∀ q, Claim.bytes p 16 q → KitMem.TagClosed E.writes q) (one : header.news h = [(p, 16)]) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (atN 6) w := by
  have inTouch : ∀ q, Claim.bytes p 16 q → touch s m h q := fun q b => .inr ⟨(p, 16), by rw [Header.mine, one]; exact List.mem_cons_self .., b⟩
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 32) (room := 4672) b)) ?_
  intro grant'
  have loc6 : baseOf w.g w.sp 0 + BitVec.ofInt 64 0 = p + BitVec.ofNat 64 0 := congrArg (· + BitVec.ofNat 64 0) x0
  have a6 := block_pair (P := touch s m h) u reach al loc6 inTouch
  let y : StateSnap := Steps.node_must.path1.after6 image w
  have viewY : y.V = pairAt w.V (baseOf w.g w.sp 0 + BitVec.ofInt 64 0) w.g 31 19 := rfl
  have spY : y.sp = low s + BitVec.ofNat 64 0 := k.sp
  have slot : ∀ {j : Nat} {x : BitVec 64}, j + 8 ≤ 32 → Saved.Spill w.V (low s + BitVec.ofNat 64 j) 8 x → Saved.Spill y.V (low s + BitVec.ofNat 64 j) 8 x :=
    fun fit old i hi => by rw [viewY]; exact (off_pair loc6 (slot_off clear inside fit i hi)).trans (old i hi)
  have words : Saved.Spill y.V (p + BitVec.ofNat 64 0) 8 0#64 ∧ Saved.Spill y.V (p + BitVec.ofNat 64 8) 8 (OpenDoor.node_must.given s) :=
    FrameSlots.storePair (V := w.V) (g := w.g) (r := 31#5) (t := 19#5) (x := 0#64) (by rfl) ((Versions.storeReg w.g 19 (by decide)).trans k.value) loc6
  have far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4704 s q → y.V q = memory s q := fun q lo has no stk => by
    rw [viewY]; exact (off_pair loc6 fun b => no (inside q b)).trans (k.far q lo has no stk)
  have loc7 : baseOf y.g y.sp 31 + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 16 := FrameSlots.move spY (by decide +kernel)
  have a7 := FrameSlots.grantAt grant' 16 8 8 (by decide) (by decide) (by decide) loc7
  have a8 := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) spY
  refine HeapRest.path far_ (Steps.node_must.path1.body (img := image) l good det origin _ w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
    a6.1 a6.2 (stack_scope h a7.1) (FrameSlots.readWord grant' (by decide) loc7 (slot (by decide) k.x19)) (FrameSlots.aligned grant' 0 (by decide) spY)
    (stack_scope h a8.1) (FrameSlots.aligned grant' 0 (by decide) spY) (FrameSlots.readPair grant' (by decide) spY (slot (by decide) k.fp) (slot (by decide) k.lr))) ?_
  let e : StateSnap := Steps.node_must.path1.out image w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
  have g : e.g = ((w.g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    unfold e Steps.node_must.path1.out Steps.node_must.path1.after8 Steps.node_must.path1.after7
    rw [Transfer.loadX]
    rfl
  refine leave l good det low_ link (e := e) ?_ ((FrameSlots.move (m := 32) spY (by decide +kernel)).trans (FrameSlots.top _ _).symm) far p [⟨p, (node (OpenDoor.node_must.given s)).map some⟩] ?_
    ⟨p, some_, al, rfl⟩ ?_
  · intro j hj lo
    rw [g]
    by_cases h30 : j = 30
    · subst h30; simp
    by_cases h29 : j = 29
    · subst h29; simp
    by_cases h19 : j = 19
    · subst h19; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact k.saved j hj (by omega) (by omega)
  · rw [g]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact x0
  · intro t walk mem V same
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    have low16 : ∀ i < 16, KitMem.Untagged (p + BitVec.ofNat 64 i) := fun i hi => heap_low u.read.low hi
    have bytes := node_bytes words.1 words.2
    refine ⟨by rw [one]; simp [node], .refl _, ?_⟩
    intro f mf
    obtain rfl := List.mem_singleton.mp mf
    refine ⟨?_, ?_⟩
    · show Usable t p ((node (OpenDoor.node_must.given s)).map some).length
      rw [node_length]
      refine Walks.usable walk u fun i hi => ?_
      obtain ⟨b, hb⟩ : ∃ b, ((node (OpenDoor.node_must.given s)).map some)[i]? = some (some b) := by
        have lt : i < (node (OpenDoor.node_must.given s)).length := by have := node_length (OpenDoor.node_must.given s); rw [List.length_map] at this; omega
        exact ⟨(node (OpenDoor.node_must.given s))[i], by rw [List.getElem?_map, List.getElem?_eq_getElem lt]; rfl⟩
      rw [mem _ (low16 i hi)]
      exact Option.isSome_iff_exists.mpr ⟨b, bytes i b hb⟩
    · intro i b hb
      have hi : i < 16 := by have := (List.getElem?_eq_some_iff.mp hb).1; rwa [node_length] at this
      exact (same _ (low16 i hi)).trans (bytes i b hb)

/-- Where the pair goes, and x19. -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = low s + BitVec.ofNat 64 0 := FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)
theorem loc2 (s : State) : baseOf (Steps.node_must.path0.after1 image (initial s)).g (Steps.node_must.path0.after1 image (initial s)).sp 31 + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)
/-- The first five instructions of `node_must`, from every start. -/
theorem begun (s : State) :
    let a := Steps.node_must.path0.out image (initial s)
    a.sp = low s + BitVec.ofNat 64 0 ∧ (∀ j (hj : j < 31), 20 ≤ j → j < 29 → a.g[j] = s.regs.gpr[j]) ∧ a.g[0] = 16#64 ∧ a.g[19] = OpenDoor.node_must.given s ∧
      Versions.Effect (memory s) a.V (low s) 32 ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] ∧
      Saved.Spill a.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[19] := by
  let a1 : StateSnap := Steps.node_must.path0.after1 image (initial s)
  intro a
  have regs1 : ∀ j (hj : j < 31), j ≠ 29 → a1.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have gA : a.g = (a1.g.setIfInBounds 19 a1.g[0]).setIfInBounds 0 16#64 := by
    unfold a Steps.node_must.path0.out Steps.node_must.path0.after4 Steps.node_must.path0.after3
    rw [Transfer.copyX _ _ _ (by decide), sixteen]
    rfl
  have a_0 : a.g[0] = 16#64 := by rw [gA]; simp
  have a_19 : a.g[19] = OpenDoor.node_must.given s := by
    rw [gA]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
    exact regs1 0 (by decide) (by decide)
  have regsA : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj lo hi
    rw [gA]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact regs1 j hj (by omega)
  have spA : a.sp = low s + BitVec.ofNat 64 0 := loc0 s
  have two : Saved.Spill a1.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧ Saved.Spill a1.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] :=
    FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) (loc0 s)
  have view1 : a1.V = pairAt (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩) (initial s).g 29 30 := rfl
  have viewA : a.V = wordAt a1.V (baseOf a1.g a1.sp 31 + BitVec.ofInt 64 16) a1.g 19 := rfl
  have eff1 : Versions.Effect (memory s) a1.V (low s) 32 := by rw [view1]; exact FrameSlots.effect (V := memory s) (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
  have effA : Versions.Effect (memory s) a.V (low s) 32 := by rw [viewA]; exact FrameSlots.effect eff1 (by decide) (by decide) (loc2 s) _
  have fpA : Saved.Spill a.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := by rw [viewA]; exact FrameSlots.carry two.1 (.inl (by decide)) (by decide) (loc2 s) _
  have lrA : Saved.Spill a.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by rw [viewA]; exact FrameSlots.carry two.2 (.inl (by decide)) (by decide) (loc2 s) _
  have x19A : Saved.Spill a.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[19] :=
    FrameSlots.storeWord (V := a1.V) ((Versions.storeReg a1.g 19 (by decide)).trans (regs1 19 (by decide) (by decide))) (loc2 s)
  exact ⟨spA, regsA, a_0, a_19, effA, fpA, lrA, x19A⟩

theorem works : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 4704) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  have l : LoadedN plan E := loaded
  obtain ⟨_, ⟨ask, _⟩, _, _, _, lent, _, library, away, init⟩ := prem
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E [] := heap
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (header.allAreas 0 s () 4704 m) := away rfl
  have clear : ∀ q, Library.Stack 4704 s q → ¬ own.whole q := fun q hit => awayFrom _ List.mem_cons_self q hit
  have stack : StackGiven (32 + 4672) E s := lent (show (4704 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have far_ := noFar (own := own) (s := s) only
  obtain ⟨there, _, call⟩ := ask (show (0x100008b0 : BitVec 64) ≠ 0#64 by decide)
  intro n ours all _ low_ link
  -- stp x29, x30, [sp, #-32]!; mov x29, sp; str x19, [sp, #16]; mov x19, x0; mov x0, #16
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have acc2 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) (loc2 s)
  refine HeapRest.start (own := own) (scope := touch s m) (fars := calls s own) start (startSnap s) ?_
  refine HeapRest.path far_ (Steps.node_must.path0.body (img := image) l good det s _ (initial s)
    (stack_scope [] acc0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) acc0.2 (stack_scope [] acc2.1) acc2.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s))) ?_
  obtain ⟨spA, regsA, a_0, a_19, effA, fpA, lrA, x19A⟩ := begun s
  generalize Steps.node_must.path0.out image (initial s) = a at spA regsA a_0 a_19 effA fpA lrA x19A ⊢
  have spA' : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 := spA.trans (BitVec.add_zero _)
  -- bl xmalloc
  have site := Library.Site.of (library := targets) (target := 0x100008b0) (i := 5) l good (by decide +kernel) there (by decide) stack spA' (by decide) (by decide) (by decide)
  have behind : ∀ w, AfterHeap 4672 a (own.bytes []) w → Kept own s w := by
    intro w after
    have clear' : ∀ q, own.bytes [] q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 32 s q := fun q ch inside => clear q (Library.frame_stack (F := 32) (room := 4672) inside) (st.within q ch)
    exact
      { sp := after.sp.trans spA
        saved := fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (regsA j hj lo hi)
        value := (after.saved 19 (by decide) (by decide) (by decide)).trans a_19
        fp := after.slot spA' grant (by decide) clear' (by decide) fpA
        lr := after.slot spA' grant (by decide) clear' (by decide) lrA
        x19 := after.slot spA' grant (by decide) clear' (by decide) x19A
        far := after.far (F := 32) spA' st.within fun q _ _ _ => Library.outside_frame (room := 4672) effA q }
  have asks : ∀ v, PathCall.Entry E 0x100008b0 (atN 5) s a v → arg 64 v 0 = 16#64 := fun v ent => (ent.regs.regs 0 (by decide) (by decide)).trans a_0
  refine HeapRest.xmalloc (k := 0) (distance := 0x100008b0) (f := xmalloc.far 0 own s) (c := xmalloc.contract () header.caller 0 own []) (sz := 16) good det site rfl rfl rfl rfl rfl
    (by change atN 5 ∈ [0 + BitVec.ofNat 64 0x10000904]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 32) spA' lq)) heap.tidy st.within (Says.IsWith.ofAssumption (a := xmalloc) () header.caller 0 own [])
    (fun v came owed c ch => by
      rw [show Steps.node_must.site image 5 = 0 + BitVec.ofNat 64 0x10000904 by decide +kernel] at came
      let b := call .call 0x10000904 (by decide) [] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    (fun v ent => ⟨by show (arg 64 v 0).toNat = 16; rw [asks v ent]; rfl, trivial⟩) (by decide) ?_
  -- It came back: ONE way, with a block.
  intro v d r w k ent w0 new _ _ after _
  rw [show Layout.pc image.node_mustPC Steps.node_must.listing 5 + 4#64 = atN 6 by decide +kernel]
  have inside : ∀ q, Claim.bytes (arg 64 d 0) 16 q → own.whole q := fun q b => st.within q (new.outOf q (heap_prefix new.size.1 b))
  refine way_block l good det far_ clear grant low_ link (behind w after) w0 new.some new.aligned new.usable inside (fun q b => heap.reach q (inside q b)) ?_
  have size : Size.of v (.reg 0) = 16 := by show (arg 64 v 0).toNat = 16; rw [asks v ent]; rfl
  simp [Header.news, xmalloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, show arg 64 d 0 ≠ 0#64 from new.some, size]

end OpenDoor.node_must
end
