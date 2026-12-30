/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import CertiFFI.Card.Tests.JointClaim.RoomFor.Code
import CertiFFI.Card.Tests.JointClaim.RoomFor.SizeCode
import CertiFFI.Card.Tests.JointClaim.RoomFor.PlusOneCode
import CertiFFI.Card.Tests.JointClaim.RoomFor.Paths
import CertiFFI.Card.Tests.JointClaim.RoomFor.SizePaths
import CertiFFI.Card.Tests.JointClaim.RoomFor.PlusOnePaths
/-! Our own example, `room_for` (room_for.c): `char *room_for(const char *s) { return malloc(strlen(s) + 1); }`, spread over three functions of the program that Lean knows: `room_for` calls `size`; `size` calls `strlen` and ends with a jump to `plus_one`; `plus_one` returns into `room_for`, which calls `malloc`.
So the BL, the jump and the RET between known functions (`heapRest_own_bl`, `_jump`, `_ret`) each run once in a call that also uses an allocator. CONDITIONAL on `strlen` and `malloc`: assumed, not proved. -/
noncomputable section
namespace CertiFFI.Card.Tests.RoomFor
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false

/-- 4608 and 4624 bytes of stack are the author's numbers. -/
def strlen : Assumption := { entry := .at_ 0x10000890, room := 4608, calls := [0x10000868], says := .library .strlen }
def malloc : Assumption := { entry := .at_ 0x10000894, room := 4624, calls := [0x1000083c], outside := .system (.gives (.reg 0)), says := .library .malloc }
/-- x0: a text that ends with a zero byte. -/
abbrev header : Header :=
  { code := fun _ => code, reaches := fun _ => [Size.code, PlusOne.code], arrays := [⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩], assumed := [strlen, malloc], free18 := true, kept := 18, answer := .bits 0 0 64 }
def left (_ : header.Held) : header.Left := ⟨(), ((), ()), (), (), (), ()⟩
/-- NULL, and nothing is left behind; or the address of a new block that is ours, as long as the text with its zero byte. Nothing is said about what stands in the block. -/
def value (_ : header.Seen) (m : header.Held) (e : End header) : Prop :=
  e = .returns ⟨0#64, (), left m, []⟩ ∨ ∃ p : BitVec 64, p ≠ 0#64 ∧ e = .returns ⟨p, (), left m, [⟨p, List.replicate m.arrays.1.length none⟩]⟩
/-- C asks for it, and the contract of `strlen` does. -/
def allowed (x : header.Seen) (_ : header.Held) : Prop := x.x 0 ≠ 0#64
def Statement (v : header.Seen → header.Held → End header → Prop) : Prop :=
  CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ((), (), ())) [] [] allowed (fun _ _ => 4640) 4640 none (fun _ => v)
theorem header_sound : header.sound 4640 = true := by decide +kernel

set_option maxRecDepth 20000
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
abbrev srcPtr (s : State) := arg 64 s 0
abbrev calls (s : State) (own : Own) := [strlen.far 0 own s, malloc.far 0 own s]
abbrev touch (s : State) (m : header.Held) := header.scope (header.allAreas 0 s () 4640 m ++ []) []
/-- The two frames of 16 bytes, one below the other. -/
abbrev low (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev targets : List (BitVec 64) := [0x10000890, 0x10000894]
abbrev sizeAt (i : Nat) : BitVec 64 := Size.Steps.size.site Size.image i
abbrev plusAt (i : Nat) : BitVec 64 := PlusOne.Steps.plus_one.site PlusOne.image i
abbrev at_ (i : Nat) : BitVec 64 := Steps.room_for.site image i

/-- `malloc(x0)`, as `HeapRest.malloc`, and the caller also learns that its view is the memory after the call. So a block that nobody has filled can be handed on. -/
theorem HeapRest.mallocView {scope : History → BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop}
    {origin : State} {h : History} {out : StateSnap} {pc target : BitVec 64} {room : Nat}
    {k distance : Nat} {f : Far} {c : Library.Contract} {targets : List (BitVec 64)} {sz : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code)
    (site : Library.Site plan E targets s pc target room out)
    (hit : fars[k]? = some f) (entry : f.entry = .at_ distance) (aim : f.target = target)
    (same : f.own = own) (kind : f.outside = .system (.gives (.reg 0))) (place : pc ∈ f.places .call)
    (clear : ∀ q, Library.Lent room out q → ¬ own.whole q)
    (d : own.Tidy h) (within : own.Within h)
    (is : ∀ v, Says.IsWith c (Known.contract own h .malloc) own h (.system (.gives (.reg 0))) v)
    (assume : ∀ v, Comes (.system .none) fars own E s (.at_ distance) .call pc target h v →
      Owed E s (.at_ distance) .call target room v → c.Owes room E v →
      (∀ q, c.Changes v q → own.bytes h q ∨ own.Taken h v f.outside q ∨ scope h q) →
      Behaves f.outside false .call c E room v own h ∧
        ∀ t record, Returns f.outside E v t record own h → own.GoesOn h ⟨k, v, t, record⟩ f.outside)
    (arg0 : out.g[0] = sz)
    (onNull : ∀ v t record w, arg 64 v 0 = sz → w.g[0] = 0#64 → arg 64 t 0 = 0#64 → w.V = memory t →
      own.Same h (⟨k, v, t, record⟩ :: h) → AfterHeap room out (own.bytes h) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w)
    (onNew : ∀ v t record w m, arg 64 v 0 = sz → w.g[0] = arg 64 t 0 → w.V = memory t →
      own.New (⟨k, v, t, record⟩ :: h) (own.bytes h) (own.given h) t (arg 64 t 0) sz.toNat m →
      AfterHeap room out (own.bytes h) w →
      HeapRest plan E scope fars own Done s t (⟨k, v, t, record⟩ :: h) (pc + 4#64) w) :
    HeapRest plan E scope fars own Done s origin h pc out := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc origin out v) =>
    (ent.regs.regs 0 (by decide) (by decide)).trans arg0
  refine HeapRest.callStays good det site hit entry aim same place clear d within assume ?_ ?_
  · intro v _
    refine ⟨(is v).owes room E trivial trivial, by rw [kind]; trivial, ?_⟩
    intro q ch
    rcases (is v).changes q ch with lib | taken
    · exact .inl lib
    · exact False.elim taken
  · intro v t record w ent _ go regs mem after _
    have av : arg 64 v 0 = sz := a0 ent
    rw [kind] at go
    have after' : AfterHeap room out (own.bytes h) w :=
      ⟨after.sp, after.saved, fun q lo has no far => after.same q lo has (fun c => no (((is v).changes q c).elim id False.elim)) far⟩
    rcases go with ⟨zero, sameH⟩ | ⟨m, fresh⟩
    · exact onNull v t record w av (by rw [regs]; exact zero) zero mem sameH after'
    · rw [Size.of, av] at fresh
      exact onNew v t record w m av (by rw [regs]; rfl) mem fresh after'

theorem noFar (only : OnlyThese plan [code, Size.code, PlusOne.code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  have outside : ∀ c ∈ [code, Size.code, PlusOne.code], ∀ i < c.text.count,
      (0x10000890#64 ≠ Layout.pc c.pc c.text i) ∧ (0x10000894#64 ≠ Layout.pc c.pc c.text i) := by
    intro c mc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mc
    rcases mc with rfl | rfl | rfl <;> decide +kernel
  have both := outside c mc i hi
  simp only [calls, List.mem_cons, List.not_mem_nil, or_false] at mf
  rcases mf with rfl | rfl
  · exact both.1 e
  · exact both.2 e

/-- What holds from the first store on: the registers that belong to the caller, their two copies on the stack, and all memory beside the stack and the library's. -/
structure Kept (own : Own) (s : State) (w : StateSnap) : Prop where
  saved : ∀ j (hj : j < 31), 19 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  fp : Saved.Spill w.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29]
  lr : Saved.Spill w.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30]
  far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4640 s q → w.V q = memory s q

/-- A state with the same memory and the same registers x19 to x28. -/
theorem Kept.same {w z : StateSnap} (k : Kept own s w) (regs : ∀ j (hj : j < 31), 19 ≤ j → j < 29 → z.g[j] = w.g[j]) (view : z.V = w.V) : Kept own s z :=
  ⟨fun j hj lo hi => (regs j hj lo hi).trans (k.saved j hj lo hi), by rw [view]; exact k.fp, by rw [view]; exact k.lr, by rw [view]; exact k.far⟩

theorem upper (s : State) : s.regs.SP_EL0 - BitVec.ofNat 64 16 = low s + BitVec.ofNat 64 16 := by
  unfold low
  rw [show BitVec.ofNat 64 32 = BitVec.ofNat 64 16 + BitVec.ofNat 64 16 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem stack_scope (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (low s) 32) p n a) : CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  exact .inl ⟨⟨⟨true, below s 4640, 4640⟩, List.mem_append_left _ List.mem_cons_self, Library.frame_stack (s := s) (F := 32) (room := 4608) (span.covers i hi)⟩, nofun⟩

/-- `stp x29, x30, [sp, #-16]!` at the start of a function: the view after it. -/
abbrev pushed (w : StateSnap) : Bytes :=
  patch w.V (w.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
    (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr w.g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr w.g))).extractLsb' (8 * j) 8)

theorem push {w : StateSnap} {k : Nat} (loc : w.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low s + BitVec.ofNat 64 k) :
    Saved.Spill (pushed w) (low s + BitVec.ofNat 64 k) 8 w.g[29] ∧ Saved.Spill (pushed w) (low s + BitVec.ofNat 64 (k + 8)) 8 w.g[30] :=
  FrameSlots.storePair (V := w.V) (Versions.storeReg w.g 29 (by decide)) (Versions.storeReg w.g 30 (by decide)) loc

theorem push_effect {w : StateSnap} {k : Nat} (old : Versions.Effect (memory s) w.V (low s) 32) (fit : k + 16 ≤ 32)
    (loc : w.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low s + BitVec.ofNat 64 k) : Versions.Effect (memory s) (pushed w) (low s) 32 :=
  FrameSlots.effect old fit (by decide) loc _

theorem push_carry {w : StateSnap} {k : Nat} {x : BitVec 64} (slot : Saved.Spill w.V (low s + BitVec.ofNat 64 k) 8 x) (above : 16 ≤ k) (small : k + 8 ≤ 32)
    (loc : w.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low s + BitVec.ofNat 64 0) : Saved.Spill (pushed w) (low s + BitVec.ofNat 64 k) 8 x :=
  FrameSlots.carry slot (.inr (by omega)) ⟨by omega, by omega⟩ loc _

/-- The end of `room_for`, for both answers of `malloc`: `ldp x29, x30, [sp], #16; ret`. -/
theorem epilogue {origin : State} {h : History} {z : StateSnap}
    (l : Steps.room_for.Loaded image plan E) (good : E.Safe) (det : CodeDet E.code)
    (apart : NoFar plan (calls s own)) (clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q) (grant : ByteBudget E s (low s) 32)
    (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (kept : Kept own s z) (sp : z.sp = low s + BitVec.ofNat 64 16)
    (res : BitVec 64) (fresh : List Fresh) (resEq : z.g[0] = res)
    (valOk : value (header.seen s (header.replies own h)) m (.returns ⟨res, (), left m, fresh⟩))
    (tellsOk : ∀ t : State, Walks (seeReset origin) (seeReset t) → (∀ q, KitMem.Untagged q → memory t q = z.V q) → ∀ V, header.Tells [] h t V fresh []) :
    HeapRest plan E (touch s m) (calls s own) own
      (fun h t => (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧
        ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
          header.Holds 0 s own m 4640 (header.allAreas 0 s () 4640 m ++ header.errnoArea own) [] h t e)
      s origin h (at_ 4) z := by
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 32) (room := 4608) b)) ?_
  intro grant'
  have acc := FrameSlots.grantAt grant' 16 16 8 (by decide) (by decide) (by decide) sp
  refine HeapRest.path apart (Steps.room_for.path1.body (img := image) l good det origin _ z s.regs.gpr[29] s.regs.gpr[30]
    (stack_scope h acc.1) (FrameSlots.aligned grant' 1 (by decide) sp) (FrameSlots.readPair grant' (by decide) sp kept.fp kept.lr)) ?_
  let e : StateSnap := Steps.room_for.path1.out image z s.regs.gpr[29] s.regs.gpr[30]
  have g : e.g = (z.g.setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := rfl
  have regs : ∀ j (hj : j < 31), 19 ≤ j → e.g[j] = s.regs.gpr[j] := by
    intro j hj lo
    rw [g]
    by_cases h30 : j = 30
    · subst h30; simp
    by_cases h29 : j = 29
    · subst h29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact kept.saved j hj lo (by omega)
  have spEnd : e.sp = s.regs.SP_EL0 := (FrameSlots.move (m := 32) sp (by decide +kernel)).trans (FrameSlots.top _ _).symm
  let V : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (z.V q) (memory s q)
  have inV : ∀ q, KitMem.Untagged q → V q = z.V q := fun q lo => by simp only [V, ite_eq_left lo]
  have outV : ∀ q, ¬ KitMem.Untagged q → V q = memory s q := fun q hi => by simp only [V, ite_eq_right hi]
  refine HeapRest.finish good det (Layout.checkedRet l (i := 5) (by decide +kernel)) low_ ((regs 30 (by decide) (by decide)).trans link) ?_
  intro t stop floats stays snap
  refine ⟨nofun, fun _ => follows_none rfl .., _, valOk, fun _ => ⟨stop, floats⟩, e.g, V, tellsOk t snap.1 snap.2.2.2.2 V, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · exact ⟨stays.trans (.ofWalks snap.1), snap.2.1, snap.2.2.1.trans spEnd, trivial, fun q lo => (snap.2.2.2.2 q lo).trans (inV q lo).symm⟩
  · exact fun j hj ge _ => regs j hj (by have : (18 : Nat) ≤ j := ge; omega)
  · show reg 64 e.g 0 = res
    simp only [reg]
    rw [← resEq]
    change ((z.g.setIfInBounds 29 _).setIfInBounds 30 _)[0] = _
    simp
  · intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [inV q lo]
      exact kept.far q lo has (fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb) (fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk)
    · exact outV q lo
  · exact ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial, trivial, trivial⟩

/-- The start of `size`: `stp x29, x30, [sp, #-16]!; mov x29, sp`, from any state in which `room_for` has saved its two registers. -/
theorem size_start {h : History} {Done : History → State → Prop} {b : StateSnap}
    (ls : Size.Steps.size.Loaded Size.image plan E) (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own)) (grant : ByteBudget E s (low s) 32)
    (spB : b.sp = low s + BitVec.ofNat 64 16) (saved : ∀ j (hj : j < 31), 19 ≤ j → j < 29 → b.g[j] = s.regs.gpr[j]) (x0 : b.g[0] = srcPtr s)
    (fp : Saved.Spill b.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29]) (lr : Saved.Spill b.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30])
    (eff : Versions.Effect (memory s) b.V (low s) 32)
    (rest : ∀ c : StateSnap, Kept own s c → c.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 → c.g[0] = srcPtr s →
      Saved.Spill c.V (low s + BitVec.ofNat 64 0) 8 b.g[29] → Saved.Spill c.V (low s + BitVec.ofNat 64 8) 8 b.g[30] →
      HeapRest plan E (touch s m) (calls s own) own Done s s h (sizeAt 2) c) :
    HeapRest plan E (touch s m) (calls s own) own Done s s h (sizeAt 0) b := by
  have loc1 : b.sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low s + BitVec.ofNat 64 0 := FrameSlots.move spB (by decide +kernel)
  have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  refine HeapRest.path far_ (Size.Steps.size.path0.body (img := Size.image) ls good det s _ b
    (stack_scope h acc1.1) (FrameSlots.aligned grant 1 (by decide) spB) acc1.2) ?_
  let c : StateSnap := Size.Steps.size.path0.out Size.image b
  have regsC : ∀ j (hj : j < 31), j ≠ 29 → c.g[j] = b.g[j] := by
    intro j hj ne
    have before : (Size.Steps.size.path0.after0 Size.image b).g = b.g := by unfold Size.Steps.size.path0.after0 ByteAccess.savePair; rfl
    unfold c Size.Steps.size.path0.out Size.Steps.size.path0.after1
    rw [before]
    exact Vector.getElem_setIfInBounds_ne hj (by omega)
  have spC : c.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 := (show c.sp = _ from loc1).trans (BitVec.add_zero _)
  have slotsC : Saved.Spill c.V (low s + BitVec.ofNat 64 0) 8 b.g[29] ∧ Saved.Spill c.V (low s + BitVec.ofNat 64 8) 8 b.g[30] := push (w := b) loc1
  have effC : Versions.Effect (memory s) c.V (low s) 32 := push_effect (w := b) eff (by decide) loc1
  have keptC : Kept own s c :=
    ⟨fun j hj lo hi => (regsC j hj (by omega)).trans (saved j hj lo hi),
     push_carry (w := b) fp (by decide) (by decide) loc1, push_carry (w := b) lr (by decide) (by decide) loc1,
     fun q _ _ _ => Library.outside_frame (room := 4608) effC q⟩
  have x0C : c.g[0] = srcPtr s := (regsC 0 (by decide) (by decide)).trans x0
  exact rest c keptC spC x0C slotsC.1 slotsC.2

/-- The way of our own functions back from `strlen`: `size` ends, jumps to `plus_one`, and that returns into `room_for`. THE JUMP AND THE RET BETWEEN KNOWN FUNCTIONS, with an allocator on the list. -/
theorem way_back {origin : State} {h : History} {Done : History → State → Prop} {w₁ : StateSnap} {n : Nat} {x29 : BitVec 64}
    (l : Steps.room_for.Loaded image plan E) (ls : Size.Steps.size.Loaded Size.image plan E) (lp : PlusOne.Steps.plus_one.Loaded PlusOne.image plan E)
    (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own)) (clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q) (grant : ByteBudget E s (low s) 32)
    (kept1 : Kept own s w₁) (sp : w₁.sp = low s + BitVec.ofNat 64 0) (w1_0 : w₁.g[0] = BitVec.ofNat 64 n)
    (fp : Saved.Spill w₁.V (low s + BitVec.ofNat 64 0) 8 x29) (lr : Saved.Spill w₁.V (low s + BitVec.ofNat 64 8) 8 (at_ 3))
    (rest : ∀ y : StateSnap, y.g[0] = BitVec.ofNat 64 (n + 1) → Kept own s y → y.sp = low s + BitVec.ofNat 64 16 → HeapRest plan E (touch s m) (calls s own) own Done s origin h (at_ 3) y) :
    HeapRest plan E (touch s m) (calls s own) own Done s origin h (sizeAt 3) w₁ := by
  -- ldp x29, x30, [sp], #16
  have sp1 := sp
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 32) (room := 4608) b)) ?_
  intro grant1
  have acc2 := FrameSlots.grantAt grant1 0 16 8 (by decide) (by decide) (by decide) sp1
  refine HeapRest.path far_ (Size.Steps.size.path1.body (img := Size.image) ls good det origin _ w₁ x29 (at_ 3)
    (stack_scope _ acc2.1) (FrameSlots.aligned grant1 0 (by decide) sp1) (FrameSlots.readPair grant1 (by decide) sp1 fp lr)) ?_
  let z : StateSnap := Size.Steps.size.path1.out Size.image w₁ x29 (at_ 3)
  have regsZ : ∀ j (hj : j < 31), j < 29 → z.g[j] = w₁.g[j] := by
    intro j hj lt
    change ((w₁.g.setIfInBounds 29 _).setIfInBounds 30 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have lrZ : z.g[30] = at_ 3 := by
    change ((w₁.g.setIfInBounds 29 _).setIfInBounds 30 _)[30] = _
    rw [Vector.getElem_setIfInBounds_self]
  -- OWN JUMP: b plus_one
  refine heapRest_own_jump (childBase := PlusOne.code.pc) (child := PlusOne.code.text) (far_.away (ls.planAt 4 (by decide))) ls lp (by decide) good det (by decide +kernel) ?_
  -- plus_one: add x0, x0, #1
  refine HeapRest.path far_ (PlusOne.Steps.plus_one.path0.body (img := PlusOne.image) lp good det origin _ { z with fl := none }) ?_
  let y : StateSnap := PlusOne.Steps.plus_one.path0.out PlusOne.image { z with fl := none }
  have regsY : ∀ j (hj : j < 31), j ≠ 0 → y.g[j] = z.g[j] := by
    intro j hj ne
    change (z.g.setIfInBounds 0 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have x0Y : y.g[0] = BitVec.ofNat 64 (n + 1) := by
    change (z.g.setIfInBounds 0 (KitL1.addSubImmU false (⟨1, 0, 0, 1, 0⟩ : AddSubImm.Fields) (snapRegs (plusAt 0) z.g z.sp 0#4)).1)[0] = _
    rw [Vector.getElem_setIfInBounds_self]
    refine (Transfer.addImm z.g (plusAt 0) z.sp 0#5 0#5 1#12 (by decide)).trans ?_
    rw [show z.g[(0#5 : BitVec 5).toNat] = BitVec.ofNat 64 n from (regsZ 0 (by decide) (by decide)).trans w1_0]
    simp [BitVec.ofNat_add]
  have keptY : Kept own s y := kept1.same (fun j hj lo hi => (regsY j hj (by omega)).trans (regsZ j hj hi)) rfl
  have spY : y.sp = low s + BitVec.ofNat 64 16 := FrameSlots.move sp1 (by decide +kernel)
  -- OWN RETURN, back into room_for
  refine heapRest_own_ret (target := at_ 3) (far_.away (lp.planAt 1 (by decide))) good det (Layout.checkedRet lp (i := 1) (by decide +kernel)) ⟨_, l.code 3 (by decide)⟩
    ((regsY 30 (by decide) (by decide)).trans lrZ) (rest y x0Y keptY spY)

/-- The call of `malloc` in `room_for`, and the end behind it. -/
theorem last_call {origin : State} {h : History} {y : StateSnap} {k : Nat}
    (l : Steps.room_for.Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own))
    (clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q) (stack16 : StackGiven (16 + 4624) E s) (grant : ByteBudget E s (low s) 32)
    (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (tidy₁ : own.Tidy h) (within₁ : own.Within h) (empty : header.news h = [])
    (thereMalloc : ∃ w, E.code 0x10000894 w) (toNatCount : (BitVec.ofNat 64 (k + 1)).toNat = m.arrays.1.length)
    (ask : ∀ v, Comes (.system .none) (calls s own) own E s (.at_ 0x10000894) .call (at_ 3) 0x10000894 h v →
      Owed E s (.at_ 0x10000894) .call 0x10000894 4624 v → (malloc.contract () header.caller 0 own h).Owes 4624 E v →
      (∀ q, (malloc.contract () header.caller 0 own h).Changes v q → own.bytes h q ∨ own.Taken h v malloc.outside q ∨ touch s m h q) →
      Behaves malloc.outside false .call (malloc.contract () header.caller 0 own h) E 4624 v own h ∧
        ∀ t record, Joint.Returns malloc.outside E v t record own h → own.GoesOn h ⟨1, v, t, record⟩ malloc.outside)
    (x0Y : y.g[0] = BitVec.ofNat 64 (k + 1)) (keptY : Kept own s y) (spY : y.sp = low s + BitVec.ofNat 64 16) :
    HeapRest plan E (touch s m) (calls s own) own
      (fun h t => (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧
        ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
          header.Holds 0 s own m 4640 (header.allAreas 0 s () 4640 m ++ header.errnoArea own) [] h t e)
      s origin h (at_ 3) y := by
  have grantTop := Library.StackGiven.frame stack16 (by decide) (by decide)
  have spY' : y.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := spY.trans (upper s).symm
  -- bl malloc
  have siteM := Library.Site.of (library := targets) (target := 0x10000894) (i := 3) l good (by decide +kernel) thereMalloc (by decide) stack16 spY' (by decide) (by decide) (by decide)
  have topClear : ∀ q, own.bytes h q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q ch inside => clear q (Library.frame_stack (F := 16) (room := 4624) inside) (within₁ q ch)
  have next : ∀ w, AfterHeap 4624 y (own.bytes h) w → Kept own s w ∧ w.sp = low s + BitVec.ofNat 64 16 := by
    intro w after
    have move : ∀ (j : Nat) (x : BitVec 64), j + 8 ≤ 16 → Saved.Spill y.V (low s + BitVec.ofNat 64 (16 + j)) 8 x → Saved.Spill w.V (low s + BitVec.ofNat 64 (16 + j)) 8 x := by
      intro j x fit old
      have same : low s + BitVec.ofNat 64 (16 + j) = s.regs.SP_EL0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 j := by rw [upper, BitVec.ofNat_add, BitVec.add_assoc]
      rw [same] at old ⊢
      exact after.slot spY' grantTop (by decide) topClear fit old
    exact ⟨⟨fun j hj lo hi => (after.saved j hj lo (by omega)).trans (keptY.saved j hj lo hi), move 0 _ (by decide) keptY.fp, move 8 _ (by decide) keptY.lr,
      after.far (F := 16) spY' within₁ keptY.far⟩, after.sp.trans spY⟩
  refine HeapRest.mallocView (k := 1) (distance := 0x10000894) (f := malloc.far 0 own s) (c := malloc.contract () header.caller 0 own h) good det siteM rfl rfl rfl rfl rfl
    (by change at_ 3 ∈ [0 + BitVec.ofNat 64 0x1000083c]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 16) spY' lq)) tidy₁ within₁ (Says.IsWith.ofAssumption (a := malloc) () header.caller 0 own h)
    ask
    x0Y ?_ ?_
  · -- NULL
    intro v₂ d₂ r₂ w₂ _ w2_0 retZero _ _ after₂
    rw [show Steps.room_for.site image 3 + 4#64 = Steps.room_for.site image 4 by decide +kernel]
    obtain ⟨kept2, sp2⟩ := next w₂ after₂
    refine epilogue l good det far_ clear grant low_ link kept2 sp2 0#64 [] w2_0 (.inl rfl) ?_
    intro t _ _ V
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    have news : header.news (⟨1, v₂, d₂, r₂⟩ :: h) = [] := by
      unfold Header.news; rw [empty]; simp [malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, retZero]
    exact ⟨by rw [news]; exact .refl _, .refl _, nofun⟩
  · -- a new block, one byte longer than the text without its zero byte
    intro v₂ d₂ r₂ w₂ mPhys av₂ w2_0 view fresh after₂
    rw [show Steps.room_for.site image 3 + 4#64 = Steps.room_for.site image 4 by decide +kernel]
    rw [toNatCount] at fresh
    obtain ⟨kept2, sp2⟩ := next w₂ after₂
    refine epilogue l good det far_ clear grant low_ link kept2 sp2 (arg 64 d₂ 0) [⟨arg 64 d₂ 0, List.replicate m.arrays.1.length none⟩] w2_0 (.inr ⟨_, fresh.some, rfl⟩) ?_
    intro t walk mem V
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    have size : Size.of v₂ (.reg 0) = m.arrays.1.length := by
      show (arg 64 v₂ 0).toNat = m.arrays.1.length
      rw [av₂]; exact toNatCount
    have news : header.news (⟨1, v₂, d₂, r₂⟩ :: h) = [(arg 64 d₂ 0, m.arrays.1.length)] := by
      unfold Header.news; rw [empty]; simp [header, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, show arg 64 d₂ 0 ≠ 0#64 from fresh.some, size]
    refine ⟨by rw [news]; simp, .refl _, ?_⟩
    intro f mf
    obtain rfl := List.mem_singleton.mp mf
    refine ⟨?_, ?_⟩
    · rw [List.length_replicate]
      refine Walks.usable walk fresh.usable fun i hi => ?_
      rw [mem _ (heap_low fresh.usable.read.low hi), view]
      exact fresh.usable.read.present i hi
    · intro i b hb
      rw [List.getElem?_replicate] at hb
      split at hb <;> cases hb

theorem works : WorksJoint header ((), (), ()) 0 allowed (fun _ _ => 4640) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  obtain ⟨l, ls, lp⟩ := loaded
  obtain ⟨_, ⟨askStrlen, askMalloc, _⟩, _, ⟨_, _, _, _, _, _, text, _⟩, okAllowed, lent, apart, library, away, init⟩ := prem
  have given : ArrayGiven ⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩ E s m.arrays.1 := text.1
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E [] := heap
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (header.allAreas 0 s () 4640 m) := away rfl
  have clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q := fun q hit => awayFrom _ List.mem_cons_self q hit
  have stack32 : StackGiven (32 + 4608) E s := lent (show (4640 : Nat) ≠ 0 by decide)
  have stack16 : StackGiven (16 + 4624) E s := stack32
  have grant := Library.StackGiven.frame stack32 (by decide) (by decide)
  have far_ := noFar (own := own) (s := s) only
  have textAway : ∀ i < m.arrays.1.length, ¬ own.whole (srcPtr s + BitVec.ofNat 64 i) :=
    fun i hi => awayFrom _ (List.mem_cons_of_mem _ List.mem_cons_self) _ ⟨i, by show i < 1 * _; omega, rfl⟩
  have textClear : ∀ i < m.arrays.1.length, ¬ Library.Stack 4640 s (srcPtr s + BitVec.ofNat 64 i) := by
    intro i hi bad
    obtain ⟨j, hj, e⟩ := bad
    rcases apart 0 1 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_pos _)) (by decide) with h | h | h | h
    · exact absurd (show true = false from h.1) (by decide)
    · have far : 4640 ≤ (srcPtr s + BitVec.ofNat 64 i - below s 4640).toNat := h i (by show i < 1 * _; omega)
      rw [e] at far
      unfold below at far
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
      omega
    · exact absurd h.1 (by simp)
    · exact absurd h (by simp)
  obtain ⟨ys, cut, nz, lentText⟩ := text_lent (L := own.whole) (room := 32 + 4608) given okAllowed textClear textAway
  have count : m.arrays.1.length = ys.length + 1 := by rw [cut]; simp
  have toNatCount : (BitVec.ofNat 64 (ys.length + 1)).toNat = m.arrays.1.length := by
    have hlow : (srcPtr s).toNat + 1 * m.arrays.1.length ≤ 2^55 := given.low
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), count]
  obtain ⟨thereStrlen, _, callStrlen⟩ := askStrlen (show (0x10000890 : BitVec 64) ≠ 0#64 by decide)
  obtain ⟨thereMalloc, _, callMalloc⟩ := askMalloc (show (0x10000894 : BitVec 64) ≠ 0#64 by decide)
  intro n ours all _ low_ link
  -- room_for: stp x29, x30, [sp, #-16]!; mov x29, sp
  have sp0 : (initial s).sp = low s + BitVec.ofNat 64 32 := FrameSlots.top _ _
  have loc0 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low s + BitVec.ofNat 64 16 := FrameSlots.move sp0 (by decide +kernel)
  have acc0 := FrameSlots.grantAt grant 16 16 16 (by decide) (by decide) (by decide) loc0
  refine HeapRest.start (own := own) (scope := touch s m) (fars := calls s own) start (startSnap s) ?_
  refine HeapRest.path far_ (Steps.room_for.path0.body (img := image) l good det s _ (initial s)
    (stack_scope [] acc0.1) (FrameSlots.aligned grant 2 (by decide) sp0) acc0.2) ?_
  let a : StateSnap := Steps.room_for.path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have spA : a.sp = low s + BitVec.ofNat 64 16 := loc0
  have slotsA : Saved.Spill a.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[29] ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[30] := push (w := initial s) loc0
  have effA : Versions.Effect (memory s) a.V (low s) 32 := push_effect (w := initial s) (fun _ _ => rfl) (by decide) loc0
  -- OWN CALL: bl size
  refine heapRest_own_bl (target := sizeAt 0) (far_.away (l.planAt 2 (by decide))) good det (Layout.checkedCall l ls good (by decide +kernel) (by decide)).1 ?_
  let b : StateSnap := Return.link (at_ 2) a
  have regsB : ∀ j (hj : j < 31), j ≠ 30 → b.g[j] = a.g[j] := fun j hj ne => Return.link_arg (at_ 2) a ⟨j, hj⟩ ne
  have lrB : b.g[30] = at_ 3 := (Return.link_lr (at_ 2) a).trans (by decide +kernel)
  refine size_start (b := b) ls good det far_ grant spA (fun j hj lo hi => (regsB j hj (by omega)).trans (regsA j hj (by omega)))
    ((regsB 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide))) slotsA.1 slotsA.2 effA ?_
  intro c keptC spC x0C fpC lrC
  -- bl strlen
  have siteS := Library.Site.of (library := targets) (target := 0x10000890) (i := 2) ls good (by decide +kernel) thereStrlen (by decide) stack32 spC (by decide) (by decide) (by decide)
  have src := source_after_heap lentText (.ofWalks (.refl _)) spC keptC.far st.within
  refine HeapRest.strlen (k := 0) (distance := 0x10000890) (f := strlen.far 0 own s) (c := strlen.contract () header.caller 0 own []) good det siteS rfl rfl rfl rfl rfl
    (by change sizeAt 2 ∈ [0 + BitVec.ofNat 64 0x10000868]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 32) spC lq)) heap.tidy st.within (Says.IsWith.ofAssumption (a := strlen) () header.caller 0 own [])
    (fun v came owed c ch => by
      have here : sizeAt 2 = 0 + BitVec.ofNat 64 0x10000868 := by decide +kernel
      rw [here] at came
      let b := callStrlen .call 0x10000868 (by decide) [] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    x0C nz src ?_
  intro v₁ d₁ r₁ w₁ w1_0 same₁ after₁ _
  rw [show sizeAt 2 + 4#64 = sizeAt 3 by decide +kernel]
  have tidy₁ : own.Tidy [⟨0, v₁, d₁, r₁⟩] := heap.tidy.same same₁
  have within₁ : own.Within [⟨0, v₁, d₁, r₁⟩] := fun q b => st.within q ((same₁.1 q).mp b)
  have frameClear : ∀ q, own.bytes [] q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 32 s q := fun q ch inside => clear q (Library.frame_stack (F := 32) (room := 4608) inside) (st.within q ch)
  have slot1 := fun {j : Nat} {x : BitVec 64} (fit : j + 8 ≤ 32) (old : Saved.Spill c.V (low s + BitVec.ofNat 64 j) 8 x) => after₁.slot spC grant (by decide) frameClear fit old
  have kept1 : Kept own s w₁ :=
    ⟨fun j hj lo hi => (after₁.saved j hj lo (by omega)).trans (keptC.saved j hj lo hi), slot1 (by decide) keptC.fp, slot1 (by decide) keptC.lr, after₁.far spC st.within keptC.far⟩
  have sp1 : w₁.sp = low s + BitVec.ofNat 64 0 := (after₁.sp.trans spC).trans (BitVec.add_zero _).symm
  have empty : header.news [⟨0, v₁, d₁, r₁⟩] = [] := by simp [Header.news, strlen, Call.new, Call.gone, Outside.handsOut, Outside.takesBack]
  refine way_back l ls lp good det far_ clear grant kept1 sp1 w1_0 (slot1 (by decide) fpC) (lrB ▸ slot1 (by decide) lrC) fun y x0Y keptY spY => ?_
  exact last_call l good det far_ clear stack16 grant low_ link tidy₁ within₁ empty thereMalloc toNatCount
    (fun v came owed c ch => by
      have here : at_ 3 = 0 + BitVec.ofNat 64 0x1000083c := by decide +kernel
      rw [here] at came
      let b := callMalloc .call 0x1000083c (by decide) [⟨0, v₁, d₁, r₁⟩] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    x0Y keptY spY


end CertiFFI.Card.Tests.RoomFor
end
