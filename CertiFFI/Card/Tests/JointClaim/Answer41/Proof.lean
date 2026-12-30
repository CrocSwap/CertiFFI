/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Answer41.Code
import CertiFFI.Card.Tests.JointClaim.Answer41.Paths
import CertiFFI.Card.Entry.CallSafety.JointMayEnd
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import CertiFFI.Card.Entry.CallSafety.FrameSlots
/-! WHAT IT DOES NOT SAY: when the program ends. `xmalloc` may end it instead of coming back (`mayEnd` in the statement); then nothing is said of what follows.
Our own example: x0 is 41 at the end, and the block of xmalloc is still held.
CONDITIONAL on `xmalloc`: an allocator of the program's own, assumed, not proved. -/
noncomputable section
namespace CertiFFI.Card.Tests.Answer41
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


/-- The only call, at 0x1000095c. x0 is the number of bytes. `true` at the end: it never answers NULL, and it MAY END THE PROGRAM instead of coming back. 4672 bytes of stack are the author's number: 4608 for the `malloc` in it, as in the other examples, and 64 for itself. A smaller number assumes more. -/
def xmalloc : Assumption := { entry := .at_ 0x100008b0, room := 4672, calls := [0x1000095c], outside := .system (.gives (.reg 0) (.every 16)), says := .library (.allocator (.gives (.reg 0) (.every 16)) false true) }
/-- x0 is a number. -/
abbrev header : Header := { code := fun _ => code, assumed := [xmalloc], free18 := true, kept := 18, answer := .bits 0 0 64 }
def nothing : header.Left := ⟨(), (), (), (), (), ()⟩
/-- The answer is 41, and ONE new block of 16 bytes is left, about whose contents nothing is said. -/
def value (_ : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  ∃ p : BitVec 64, p ≠ 0#64 ∧ e = .returns ⟨41#64, (), nothing, [⟨p, List.replicate 16 none⟩]⟩
/-- 16 bytes of our own frame, 4672 for xmalloc. -/
theorem header_sound : header.sound 4688 = true := by decide +kernel

variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
abbrev given (s : State) : BitVec 64 := arg 64 s 0
abbrev calls (s : State) (own : Own) := [xmalloc.far 0 own s]
abbrev touch (s : State) (m : header.Held) := header.scope (header.allAreas 0 s () 4688 m ++ []) []
abbrev low (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 16
abbrev targets : List (BitVec 64) := [0x100008b0]
abbrev atN (i : Nat) : BitVec 64 := Steps.answer41.site image i
abbrev LoadedN (plan : AccessPlan) (E : Env) := Steps.answer41.Loaded image plan E

theorem noFar (only : OnlyThese plan [code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  have outside : ∀ c ∈ [code], ∀ i < c.text.count, 0x100008b0#64 ≠ Layout.pc c.pc c.text i := by
    intro c mc
    obtain rfl := List.mem_singleton.mp mc
    decide +kernel
  obtain rfl := List.mem_singleton.mp mf
  exact outside c mc i hi e

theorem fortyone (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 41, 0⟩ : MoveWide.Fields) g = 41#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 41, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 41#64
  decide +kernel
theorem sixteen (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) g = 16#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 16, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 16#64
  decide +kernel

/-! ## What stays as it was -/
/-- From the first store on: our place on the stack, the registers x19 to x28, the two saved ones, and all memory beside the stack and the library's. -/
structure Kept (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = low s + BitVec.ofNat 64 0
  saved : ∀ j (hj : j < 31), 19 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  fp : Saved.Spill w.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill w.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4688 s q → w.V q = memory s q

theorem stack_scope (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (low s) 16) p n a) : CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  exact .inl ⟨⟨⟨true, below s 4688, 4688⟩, List.mem_append_left _ List.mem_cons_self, Library.frame_stack (s := s) (F := 16) (room := 4672) (span.covers i hi)⟩, nofun⟩

abbrev Goal (E : Env) (s : State) (m : header.Held) (own : Own) (h : History) (t : State) : Prop :=
  (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧
    ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
      header.Holds 0 s own m 4688 (header.allAreas 0 s () 4688 m ++ header.errnoArea own) [] h t e

/-- The `ret` of `answer41`. -/
theorem leave {origin : State} {h : History} {e : StateSnap} (l : LoadedN plan E) (good : E.Safe) (det : CodeDet E.code)
    (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (regs : ∀ j (hj : j < 31), 19 ≤ j → e.g[j] = s.regs.gpr[j]) (spEnd : e.sp = s.regs.SP_EL0)
    (far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4688 s q → e.V q = memory s q)
    (res : BitVec 64) (fresh : List Fresh) (resEq : e.g[0] = res)
    (valOk : value (header.seen s (header.replies own h)) m (.returns ⟨res, (), nothing, fresh⟩))
    (tellsOk : ∀ t : State, Walks (seeReset origin) (seeReset t) → (∀ q, KitMem.Untagged q → memory t q = e.V q) → ∀ V : Bytes, (∀ q, KitMem.Untagged q → V q = e.V q) → header.Tells [] h t V fresh []) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (atN 6) e := by
  let V : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (e.V q) (memory s q)
  have inV : ∀ q, KitMem.Untagged q → V q = e.V q := fun q lo => by simp only [V, ite_eq_left lo]
  have outV : ∀ q, ¬ KitMem.Untagged q → V q = memory s q := fun q hi => by simp only [V, ite_eq_right hi]
  refine HeapRest.finish good det (Layout.checkedRet l (i := 6) (by decide +kernel)) low_ ((regs 30 (by decide) (by decide)).trans link) ?_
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

/-- xmalloc came back: the function puts its number into x0 and returns. -/
theorem way_block {origin : State} {h : History} {w : StateSnap} {p : BitVec 64}
    (l : LoadedN plan E) (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own))
    (clear : ∀ q, Library.Stack 4688 s q → ¬ own.whole q) (grant : ByteBudget E s (low s) 16) (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (k : Kept own s w) (some_ : p ≠ 0#64) (u : Usable origin p 16) (there : ∀ i < 16, (w.V (p + BitVec.ofNat 64 i)).isSome = true) (one : header.news h = [(p, 16)]) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s origin h (atN 4) w := by
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 16) (room := 4672) b)) ?_
  intro grant'
  have a5 := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) k.sp
  refine HeapRest.path far_ (Steps.answer41.path1.body (img := image) l good det origin _ w s.regs.gpr[29] s.regs.gpr[30]
    (stack_scope h a5.1) (FrameSlots.aligned grant' 0 (by decide) k.sp) (FrameSlots.readPair grant' (by decide) k.sp k.fp k.lr)) ?_
  let e : StateSnap := Steps.answer41.path1.out image w s.regs.gpr[29] s.regs.gpr[30]
  have g : e.g = ((w.g.setIfInBounds 0 41#64).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    unfold e Steps.answer41.path1.out Steps.answer41.path1.after5 Steps.answer41.path1.after4
    rw [fortyone]
  refine leave l good det low_ link (e := e) ?_ ((FrameSlots.move (m := 16) k.sp (by decide +kernel)).trans (FrameSlots.top _ _).symm) k.far 41#64 [⟨p, List.replicate 16 none⟩] ?_
    ⟨p, some_, rfl⟩ ?_
  · intro j hj lo
    rw [g]
    by_cases h30 : j = 30
    · subst h30; simp
    by_cases h29 : j = 29
    · subst h29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact k.saved j hj (by omega) (by omega)
  · rw [g]
    simp
  · intro t walk mem V same
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    refine ⟨by rw [one]; simp, .refl _, ?_⟩
    intro f mf
    obtain rfl := List.mem_singleton.mp mf
    refine ⟨?_, ?_⟩
    · show Usable t p (List.replicate 16 (none : Option (BitVec 8))).length
      rw [List.length_replicate]
      refine Walks.usable walk u fun i hi => ?_
      rw [mem _ (heap_low u.read.low hi)]
      exact there i hi
    · intro i b hb
      rw [List.getElem?_replicate] at hb
      split at hb <;> simp at hb

/-- Where the pair goes. -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = low s + BitVec.ofNat 64 0 := FrameSlots.move (FrameSlots.top _ 16) (by decide +kernel)
/-- The first three instructions, from every start. -/
theorem begun (s : State) :
    let a := Steps.answer41.path0.out image (initial s)
    a.sp = low s + BitVec.ofNat 64 0 ∧ (∀ j (hj : j < 31), 19 ≤ j → j < 29 → a.g[j] = s.regs.gpr[j]) ∧ a.g[0] = 16#64 ∧
      Versions.Effect (memory s) a.V (low s) 16 ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
  intro a
  have two : Saved.Spill a.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧ Saved.Spill a.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] :=
    FrameSlots.storePair (V := memory s) (g := s.regs.gpr) (r := 29#5) (t := 30#5) (Versions.storeReg _ 29 (by decide)) (Versions.storeReg _ 30 (by decide)) (loc0 s)
  have gA : ∀ j (hj : j < 31), j ≠ 29 → a.g[j] = (s.regs.gpr.setIfInBounds 0 16#64)[j] := by
    intro j hj ne
    unfold a Steps.answer41.path0.out Steps.answer41.path0.after2 Steps.answer41.path0.after1
    rw [sixteen]
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have view1 : a.V = patch (memory s) ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16 (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  refine ⟨loc0 s, ?_, ?_, by rw [view1]; exact FrameSlots.effect (V := memory s) (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _, two.1, two.2⟩
  · intro j hj lo hi
    rw [gA j hj (by omega)]
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  · rw [gA 0 (by decide) (by decide)]; simp

theorem works : WorksJoint header ((), ()) 0 (fun _ _ => True) (fun _ _ => 4688) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  have l : LoadedN plan E := loaded
  obtain ⟨_, ⟨ask, _⟩, _, _, _, lent, _, library, away, init⟩ := prem
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E [] := heap
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (header.allAreas 0 s () 4688 m) := away rfl
  have clear : ∀ q, Library.Stack 4688 s q → ¬ own.whole q := fun q hit => awayFrom _ List.mem_cons_self q hit
  have stack : StackGiven (16 + 4672) E s := lent (show (4688 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have far_ := noFar (own := own) (s := s) only
  obtain ⟨there, _, call⟩ := ask (show (0x100008b0 : BitVec 64) ≠ 0#64 by decide)
  intro n ours all _ low_ link
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  refine HeapRest.start (own := own) (scope := touch s m) (fars := calls s own) start (startSnap s) ?_
  refine HeapRest.path far_ (Steps.answer41.path0.body (img := image) l good det s _ (initial s)
    (stack_scope [] acc0.1) (FrameSlots.aligned grant 1 (by decide) (FrameSlots.top _ 16)) acc0.2) ?_
  obtain ⟨spA, regsA, a_0, effA, fpA, lrA⟩ := begun s
  generalize Steps.answer41.path0.out image (initial s) = a at spA regsA a_0 effA fpA lrA ⊢
  have spA' : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := spA.trans (BitVec.add_zero _)
  -- bl xmalloc
  have site := Library.Site.of (library := targets) (target := 0x100008b0) (i := 3) l good (by decide +kernel) there (by decide) stack spA' (by decide) (by decide) (by decide)
  have behind : ∀ w, AfterHeap 4672 a (own.bytes []) w → Kept own s w := by
    intro w after
    have clear' : ∀ q, own.bytes [] q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q ch inside => clear q (Library.frame_stack (F := 16) (room := 4672) inside) (st.within q ch)
    exact
      { sp := after.sp.trans spA
        saved := fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (regsA j hj lo hi)
        fp := after.slot spA' grant (by decide) clear' (by decide) fpA
        lr := after.slot spA' grant (by decide) clear' (by decide) lrA
        far := after.far (F := 16) spA' st.within fun q _ _ _ => Library.outside_frame (room := 4672) effA q }
  have asks : ∀ v, PathCall.Entry E 0x100008b0 (atN 3) s a v → arg 64 v 0 = 16#64 := fun v ent => (ent.regs.regs 0 (by decide) (by decide)).trans a_0
  refine HeapRest.xmalloc (k := 0) (distance := 0x100008b0) (f := xmalloc.far 0 own s) (c := xmalloc.contract () header.caller 0 own []) (sz := 16) good det site rfl rfl rfl rfl rfl
    (by change atN 3 ∈ [0 + BitVec.ofNat 64 0x1000095c]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 16) spA' lq)) heap.tidy st.within (Says.IsWith.ofAssumption (a := xmalloc) () header.caller 0 own [])
    (fun v came owed c ch => by
      rw [show Steps.answer41.site image 3 = 0 + BitVec.ofNat 64 0x1000095c by decide +kernel] at came
      let b := call .call 0x1000095c (by decide) [] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    (fun v ent => ⟨by show (arg 64 v 0).toNat = 16; rw [asks v ent]; rfl, trivial⟩) (by decide) ?_
  -- It came back: ONE way, with a block.
  intro v d r w k ent w0 new _ V_ after _
  rw [show Layout.pc image.answer41PC Steps.answer41.listing 3 + 4#64 = atN 4 by decide +kernel]
  refine way_block l good det far_ clear grant low_ link (behind w after) new.some new.usable (fun i hi => by rw [V_]; exact new.usable.read.present i hi) ?_
  have size : Size.of v (.reg 0) = 16 := by show (arg 64 v 0).toNat = 16; rw [asks v ent]; rfl
  simp [Header.news, xmalloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, show arg 64 d 0 ≠ 0#64 from new.some, size]

end CertiFFI.Card.Tests.Answer41
end
