/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import CertiFFI.Card.Entry.CallSafety.JointHeapExit
import CertiFFI.Card.Entry.CallSafety.JointHeapView
import CertiFFI.Card.Tests.JointClaim.TwoBlocks.Code
import CertiFFI.Card.Tests.JointClaim.TwoBlocks.Paths
/-! `void *two(unsigned long n) { void *p = malloc(n); if (!p) stop(); void *q = malloc(n); if (!q) stop(); free(q); return p; }`: a new block of `n` bytes, or the end of the program at `stop`, and that only if one of the two calls of `malloc` answered NULL. At the second one the first block is still given out.
CONDITIONAL on `malloc` and `free`: assumed, not proved. Nothing is said about `stop`. -/
noncomputable section
namespace CertiFFI.Card.Tests.JointClaim.TwoBlocks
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

/-- 4608 bytes of stack are the author's number, for both. -/
def malloc : Assumption := { entry := .at_ 0x10000040, room := 4608, calls := [0x10000010, 0x10000020], outside := .system (.gives (.reg 0)), says := .library .malloc }
def free : Assumption := { entry := .at_ 0x10000070, room := 4608, calls := [0x10000028], outside := .system (.takes 0), says := .library .free }
abbrev header : Header := { code := fun _ => code, assumed := [malloc, free], listed := [0], exits := [⟨0x10000060, .void⟩], free18 := true, kept := 18, answer := .bits 0 0 64 }
def nothing : header.Left := ⟨(), (), (), (), (), ()⟩
/-- `n` bytes at `p`, about whose contents nothing is said. -/
abbrev blank (p n : BitVec 64) : Fresh := ⟨p, List.replicate n.toNat none⟩
/-- Two calls, `malloc(n)` each. If the first answers NULL, the function leaves at `stop`, with no block left behind. If the second does, it leaves there, too, and the first block is still given out. Otherwise it returns the first block, and the second one is given back. -/
def answer (n : BitVec 64) : List Reply → End header
  | [] => .asks ⟨0, Nat.zero_lt_two⟩ [some n]
  | [p] => if p.x0 = 0#64 then .leaves ⟨0, Nat.zero_lt_one⟩ () nothing [] [] else .asks ⟨0, Nat.zero_lt_two⟩ [some n]
  | p :: q :: _ => if q.x0 = 0#64 then .leaves ⟨0, Nat.zero_lt_one⟩ () nothing [blank p.x0 n] [] else .returns ⟨p.x0, (), nothing, [blank p.x0 n]⟩
def value (c : header.Seen) (_ : header.Held) : End header := answer (c.x 0) c.replies
theorem header_sound : header.sound 4640 = true := by decide +kernel

variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
abbrev given (s : State) : BitVec 64 := arg 64 s 0
abbrev calls (s : State) (own : Own) := header.fars 0 own s
abbrev touch (s : State) (m : header.Held) := header.scope (header.allAreas 0 s () 4640 m ++ []) []
abbrev low (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev targets : List (BitVec 64) := [0x10000040, 0x10000070]
abbrev at' (i : Nat) : BitVec 64 := Steps.two.site image i
abbrev Loaded' (plan : AccessPlan) (E : Env) := Steps.two.Loaded image plan E

/-- Neither `malloc` nor `free` nor `stop` lies in our code. -/
theorem noFar (only : OnlyThese plan [code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  obtain rfl := List.mem_singleton.mp mc
  have away : ∀ i < code.text.count, (0 : BitVec 64) + BitVec.ofNat 64 0x10000040 ≠ Layout.pc code.pc code.text i ∧ (0 : BitVec 64) + BitVec.ofNat 64 0x10000070 ≠ Layout.pc code.pc code.text i ∧ (0 : BitVec 64) + BitVec.ofNat 64 0x10000060 ≠ Layout.pc code.pc code.text i := by decide +kernel
  have mf : f ∈ header.assumed.map (Assumption.far 0 own s) ++ header.exits.map (fun e => { own := own, outside := .quiet, entry := .at_ e.distance, target := e.start 0, places := fun _ => [], mayEnd := false }) := mf
  rcases List.mem_append.mp mf with m | m
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp ma with rfl | ma
    · exact (away i hi).1 e
    · obtain rfl := List.mem_singleton.mp ma
      exact (away i hi).2.1 e
  · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp m
    obtain rfl := List.mem_singleton.mp ma
    exact (away i hi).2.2 e

theorem arg_of (v : State) (r : Nat) (h : r < 31) : arg 64 v r = v.regs.gpr[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [arg, Claim.reg, h, hi]

theorem stack_scope (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (low s) 32) p n a) : CertiFFI.Card.Interrupt.SpanAt (touch s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  exact .inl ⟨⟨⟨true, below s 4640, 4640⟩, List.mem_append_left _ List.mem_cons_self, Library.frame_stack (s := s) (F := 32) (room := 4608) (span.covers i hi)⟩, nofun⟩

abbrev Goal (E : Env) (s : State) (m : header.Held) (own : Own) (h : History) (t : State) : Prop :=
  (true = true → header.Follows 0 own E (exactly value) s m h) ∧
    ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
      header.Holds 0 s own m 4640 (header.allAreas 0 s () 4640 m ++ header.errnoArea own) [] h t e

/-! ## The function's own steps -/
/-- What holds from the first store to the end. x20 holds `n`. -/
structure Mid (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = low s + BitVec.ofNat 64 0
  saved : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  fp : Saved.Spill w.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill w.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  r19 : Saved.Spill w.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  r20 : Saved.Spill w.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[20]
  far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4640 s q → w.V q = memory s q
  count : w.g[20] = arg 64 s 0
theorem Mid.same {w z : StateSnap} (k : Mid own s w) (sp : z.sp = w.sp) (view : z.V = w.V) (regs : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → z.g[j] = w.g[j]) : Mid own s z :=
  ⟨sp.trans k.sp, fun j hj lo hi => (regs j hj (by omega) hi).trans (k.saved j hj lo hi), by rw [view]; exact k.fp, by rw [view]; exact k.lr, by rw [view]; exact k.r19, by rw [view]; exact k.r20, by rw [view]; exact k.far,
    (regs 20 (by decide) (by decide) (by decide)).trans k.count⟩

theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = low s + BitVec.ofNat 64 0 := FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)
theorem loc2 (s : State) : (Steps.two.path0.after1 image (initial s)).sp + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 16 := FrameSlots.move (loc0 s) (by decide +kernel)
theorem first_regs (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) : (Steps.two.path0.after1 image (initial s)).g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  exact Vector.getElem_setIfInBounds_ne _ (by omega)
/-- The two stores write into the frame of 32 bytes and nowhere else. -/
theorem framed (s : State) : Versions.Effect (memory s) (Steps.two.path0.out image (initial s)).V (low s) 32 := by
  have one : Versions.Effect (memory s) (Steps.two.path0.after1 image (initial s)).V (low s) 32 := by
    simp only [Steps.two.path0.after1, Steps.two.path0.after0, ByteAccess.savePair]
    exact FrameSlots.effect (j := 0) (size := 16) (V := memory s) (fun _ _ => rfl) (n := 32) (by decide) (by decide) (loc0 s) _
  simp only [Steps.two.path0.out, Steps.two.path0.after3, Steps.two.path0.after2]
  exact FrameSlots.effect (j := 16) (size := 16) one (n := 32) (by decide) (by decide) (loc2 s) _
theorem begun (s : State) : Mid own s (Steps.two.path0.out image (initial s)) ∧ (Steps.two.path0.out image (initial s)).g[0] = given s := by
  have val : (Steps.two.path0.out image (initial s)).g = (Steps.two.path0.after1 image (initial s)).g.setIfInBounds 20 (Steps.two.path0.after1 image (initial s)).g[0] := by
    unfold Steps.two.path0.out Steps.two.path0.after3 Steps.two.path0.after2
    rw [Transfer.copyX _ _ _ (by decide)]
    rfl
  have one := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) (loc0 s)
  have two := FrameSlots.storePair (V := (Steps.two.path0.after1 image (initial s)).V) (Versions.storeReg (Steps.two.path0.after1 image (initial s)).g 19 (by decide)) (Versions.storeReg (Steps.two.path0.after1 image (initial s)).g 20 (by decide)) (loc2 s)
  refine ⟨⟨loc0 s, ?_, ?_, ?_, ?_, ?_, fun q _ _ _ stk => Library.outside_frame (room := 4608) (F := 32) (s := s) (framed s) q stk, ?_⟩, ?_⟩
  · intro j hj lo hi
    rw [val, Vector.getElem_setIfInBounds_ne _ (by omega)]
    exact first_regs s j hj (by omega)
  · simp only [Steps.two.path0.out, Steps.two.path0.after3, Steps.two.path0.after2]
    exact FrameSlots.carry (V := (Steps.two.path0.after1 image (initial s)).V) (j := 16) (size := 16) one.1 (.inl (by decide)) (by decide) (loc2 s) _
  · simp only [Steps.two.path0.out, Steps.two.path0.after3, Steps.two.path0.after2]
    exact FrameSlots.carry (V := (Steps.two.path0.after1 image (initial s)).V) (j := 16) (size := 16) one.2 (.inl (by decide)) (by decide) (loc2 s) _
  · exact first_regs s 19 (by decide) (by decide) ▸ two.1
  · exact first_regs s 20 (by decide) (by decide) ▸ two.2
  · rw [val]
    simp [first_regs s 0 (by decide) (by decide), arg_of s 0 (by decide)]
  · rw [val]
    simp [first_regs s 0 (by decide) (by decide), arg_of s 0 (by decide)]
/-- Behind the first `malloc`: x19 takes the block, x0 gets `n` again. -/
theorem second (w : StateSnap) : (Steps.two.path2.out image w).g[0] = w.g[20] ∧ (Steps.two.path2.out image w).g[19] = w.g[0] ∧ ∀ j (hj : j < 31), 20 ≤ j → j < 29 → (Steps.two.path2.out image w).g[j] = w.g[j] := by
  have val : (Steps.two.path2.out image w).g = (w.g.setIfInBounds 19 w.g[0]).setIfInBounds 0 w.g[20] := by
    unfold Steps.two.path2.out Steps.two.path2.after7 Steps.two.path2.after6
    rw [Transfer.copyX _ _ _ (by decide), Transfer.copyX _ _ _ (by decide)]
    change (w.g.setIfInBounds 19 w.g[0]).setIfInBounds 0 (w.g.setIfInBounds 19 w.g[0])[20] = _
    simp
  refine ⟨by rw [val]; simp, by rw [val]; simp, fun j hj lo hi => ?_⟩
  rw [val]
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
/-- The end: x0 takes the first block, and the saved registers come back. -/
theorem last_ (w : StateSnap) (k : Mid own s w) : (Steps.two.path5.out image w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g[0] = w.g[19] ∧
    ∀ j (hj : j < 31), 19 ≤ j → (Steps.two.path5.out image w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g[j] = s.regs.gpr[j] := by
  have val : (Steps.two.path5.out image w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g =
      ((((w.g.setIfInBounds 0 w.g[19]).setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 20 s.regs.gpr[20]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    unfold Steps.two.path5.out Steps.two.path5.after13 Steps.two.path5.after12 Steps.two.path5.after11
    rw [Transfer.copyX _ _ _ (by decide)]
    rfl
  refine ⟨by rw [val]; simp, fun j hj lo => ?_⟩
  rw [val]
  by_cases h19 : j = 19; · subst j; simp
  by_cases h20 : j = 20; · subst j; simp
  by_cases h29 : j = 29; · subst j; simp
  by_cases h30 : j = 30; · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact k.saved j hj (by omega) (by omega)

/-! ## The list of calls -/
theorem asks {v : State} (asked : arg 64 v 0 = given s) : Known.malloc.Asks v [some (given s)] := by
  refine ⟨rfl, ?_⟩
  intro r x hit
  rcases r with _ | r
  · obtain rfl : given s = x := Option.some.inj (Option.some.inj hit)
    exact asked
  · cases hit
theorem follows₁ {v t : State} {r : Dealt} (asked : arg 64 v 0 = given s) : header.Follows 0 own E (exactly value) s m [⟨0, v, t, r⟩] :=
  ⟨trivial, fun _ => ⟨⟨0, Nat.zero_lt_two⟩, [some (given s)], rfl, rfl, asks asked⟩⟩
theorem follows₂ {v t v' t' : State} {r r' : Dealt} (asked : arg 64 v 0 = given s) (some_ : arg 64 t 0 ≠ 0#64) (again : arg 64 v' 0 = given s) : header.Follows 0 own E (exactly value) s m [⟨0, v', t', r'⟩, ⟨0, v, t, r⟩] := by
  refine ⟨follows₁ asked, fun _ => ⟨⟨0, Nat.zero_lt_two⟩, [some (given s)], ?_, rfl, asks again⟩⟩
  rw [arg_of t 0 (by decide)] at some_
  exact (ite_eq_right some_).symm
theorem follows₃ {f : Call} {h : History} (other : f.number = 1) (before : header.Follows 0 own E (exactly value) s m h) : header.Follows 0 own E (exactly value) s m (f :: h) :=
  ⟨before, fun mem => by rw [other] at mem; cases List.mem_singleton.mp mem⟩
theorem said₁ {v t : State} {r : Dealt} (null : arg 64 t 0 = 0#64) : exactly value (header.seen s (header.replies own [⟨0, v, t, r⟩])) m (.leaves ⟨0, Nat.zero_lt_one⟩ () nothing [] []) := by
  rw [arg_of t 0 (by decide)] at null
  exact (ite_eq_left null).symm
theorem said₂ {v t v' t' : State} {r r' : Dealt} (null : arg 64 t' 0 = 0#64) : exactly value (header.seen s (header.replies own [⟨0, v', t', r'⟩, ⟨0, v, t, r⟩])) m (.leaves ⟨0, Nat.zero_lt_one⟩ () nothing [blank (arg 64 t 0) (given s)] []) := by
  rw [arg_of t' 0 (by decide)] at null
  rw [arg_of t 0 (by decide)]
  exact (ite_eq_left null).symm
theorem said₃ {v t v' t' v'' t'' : State} {r r' r'' : Dealt} (some_ : arg 64 t' 0 ≠ 0#64) : exactly value (header.seen s (header.replies own [⟨1, v'', t'', r''⟩, ⟨0, v', t', r'⟩, ⟨0, v, t, r⟩])) m (.returns ⟨arg 64 t 0, (), nothing, [blank (arg 64 t 0) (given s)]⟩) := by
  rw [arg_of t' 0 (by decide)] at some_
  rw [arg_of t 0 (by decide)]
  exact (ite_eq_right some_).symm

/-! ## Both ends -/
theorem others {h : History} {w : StateSnap} (k : Mid own s w) {V : Bytes} (inV : ∀ q, KitMem.Untagged q → V q = w.V q) (outV : ∀ q, ¬ KitMem.Untagged q → V q = memory s q) :
    Others header.outside header.library own s (header.allAreas 0 s () 4640 m ++ header.errnoArea own) V (header.still [] h) := by
  intro q has outside no
  by_cases lo : KitMem.Untagged q
  · rw [inV q lo]
    exact k.far q lo has (fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb) (fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk)
  · exact outV q lo
/-- One block is still given out, and nothing is said about its bytes. -/
theorem tells_one {h : History} {z : State} {V : Bytes} {p n : BitVec 64} (news : header.news h = [(p, n.toNat)]) (u : Usable z p n.toNat) : header.Tells [] h z V [blank p n] [] := by
  unfold Header.Tells
  rw [show header.allocates = true by rfl]
  refine ⟨by rw [news]; simp, .refl _, fun f mf => ?_⟩
  obtain rfl := List.mem_singleton.mp mf
  refine ⟨by show Usable z p (List.replicate n.toNat none).length; rw [List.length_replicate]; exact u, fun i b hit => ?_⟩
  obtain ⟨_, hit⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem_replicate] at hit
  cases hit
/-- The call of `stop`, from both places. -/
theorem way_stop {t : State} {h : History} {w : StateSnap} {fresh : List Fresh} (l : Loaded' plan E) (good : E.Safe) (det : CodeDet E.code) (there : ∃ w, E.code 0x10000060#64 w) (k : Mid own s w)
    (fol : header.Follows 0 own E (exactly value) s m h) (val : exactly value (header.seen s (header.replies own h)) m (.leaves ⟨0, Nat.zero_lt_one⟩ () nothing fresh []))
    (tells : ∀ z V, Walks (seeReset t) (seeReset z) → (∀ q, KitMem.Untagged q → memory z q = w.V q) → header.Tells [] h z V fresh []) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s t h (at' 15) w := by
  refine HeapRest.leaveCall l there good det (i := 15) (by decide +kernel) ?_
  intro z atExit _ stays snap
  let V : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (w.V q) (memory s q)
  have inV : ∀ q, KitMem.Untagged q → V q = w.V q := fun q lo => by simp only [V, ite_eq_left lo]
  have outV : ∀ q, ¬ KitMem.Untagged q → V q = memory s q := fun q hi => by simp only [V, ite_eq_right hi]
  refine ⟨fun _ => fol, _, val, fun _ => atExit, z.regs.gpr, 32, none, V, tells z V snap.1 snap.2.2.2.2, ?_, by decide, by decide, trivial, others k inV outV, ?_⟩
  · exact ⟨stays.trans (.ofWalks snap.1), rfl, snap.2.2.1.trans (k.sp.trans (BitVec.add_zero _)), trivial, fun q lo => (snap.2.2.2.2 q lo).trans (inV q lo).symm⟩
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
/-- The last instruction, with the saved registers back in place. -/
theorem way_ret {t : State} {h : History} {w e : StateSnap} {p : BitVec 64} {fresh : List Fresh} (l : Loaded' plan E) (good : E.Safe) (det : CodeDet E.code) (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (k : Mid own s w)
    (e0 : e.g[0] = p) (regs : ∀ j (hj : j < 31), 19 ≤ j → e.g[j] = s.regs.gpr[j]) (spE : e.sp = s.regs.SP_EL0) (viewE : e.V = w.V)
    (fol : header.Follows 0 own E (exactly value) s m h) (val : exactly value (header.seen s (header.replies own h)) m (.returns ⟨p, (), nothing, fresh⟩))
    (tells : ∀ z V, Walks (seeReset t) (seeReset z) → (∀ q, KitMem.Untagged q → memory z q = w.V q) → header.Tells [] h z V fresh []) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s t h (at' 14) e := by
  let V : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (w.V q) (memory s q)
  have inV : ∀ q, KitMem.Untagged q → V q = w.V q := fun q lo => by simp only [V, ite_eq_left lo]
  have outV : ∀ q, ¬ KitMem.Untagged q → V q = memory s q := fun q hi => by simp only [V, ite_eq_right hi]
  refine HeapRest.finish good det (Layout.checkedRet l (i := 14) (by decide +kernel)) low_ ((regs 30 (by decide) (by decide)).trans link) ?_
  intro z stop floats stays snap
  refine ⟨fun _ => fol, _, val, fun _ => ⟨stop, floats⟩, e.g, V, tells z V snap.1 (fun q lo => (snap.2.2.2.2 q lo).trans (congrFun viewE q)), ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, others k inV outV, ?_⟩
  · exact ⟨stays.trans (.ofWalks snap.1), snap.2.1, snap.2.2.1.trans spE, trivial, fun q lo => (snap.2.2.2.2 q lo).trans ((congrFun viewE q).trans (inV q lo).symm)⟩
  · exact fun j hj ge n18 => regs j hj (by have : (18 : Nat) ≤ j := ge; have : j ≠ 18 := fun e => absurd (n18 e) (by decide); omega)
  · show reg 64 e.g 0 = _
    simp only [reg]
    exact e0
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
/-- From the return of `free` to our own. -/
theorem way_back {t : State} {h : History} {w : StateSnap} {p : BitVec 64} {fresh : List Fresh} (l : Loaded' plan E) (good : E.Safe) (det : CodeDet E.code) (far_ : NoFar plan (calls s own))
    (clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q) (grant : ByteBudget E s (low s) 32) (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (k : Mid own s w) (x19 : w.g[19] = p)
    (fol : header.Follows 0 own E (exactly value) s m h) (val : exactly value (header.seen s (header.replies own h)) m (.returns ⟨p, (), nothing, fresh⟩))
    (tells : ∀ z V, Walks (seeReset t) (seeReset z) → (∀ q, KitMem.Untagged q → memory z q = w.V q) → header.Tells [] h z V fresh []) :
    HeapRest plan E (touch s m) (calls s own) own (Goal E s m own) s t h (at' 11) w := by
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 32) (room := 4608) b)) ?_
  intro grant'
  have at16 : (Steps.two.path5.after11 image w).sp + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 16 := FrameSlots.move k.sp (by decide +kernel)
  have acc := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) k.sp
  have acc16 := FrameSlots.grantAt grant' 16 16 8 (by decide) (by decide) (by decide) at16
  refine HeapRest.path far_ (Steps.two.path5.body (img := image) l good det t _ w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    (stack_scope _ acc16.1) (FrameSlots.aligned grant' 0 (by decide) k.sp) (FrameSlots.readPair grant' (by decide) at16 k.r19 k.r20)
    (stack_scope _ acc.1) (FrameSlots.aligned grant' 0 (by decide) k.sp) (FrameSlots.readPair grant' (by decide) k.sp k.fp k.lr)) ?_
  have spE : (Steps.two.path5.out image w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move (m := 32) k.sp (by decide +kernel)).trans (FrameSlots.top _ _).symm
  exact way_ret l good det low_ link k ((last_ w k).1.trans x19) (last_ w k).2 spE rfl fol val tells

/-- `p` is ours and lies outside of the library's memory: it can still be used after everything that came between. -/
theorem still_there {a z : State} {p : BitVec 64} {n : Nat} (u : Usable a p n) (stays : StaysFor (Claim.bytes p n) a z) {V : Bytes} (has : ∀ i < n, (V (p + BitVec.ofNat 64 i)).isSome = true) (same : ∀ q, KitMem.Untagged q → memory z q = V q) : Usable z p n :=
  stays.usable u fun i hi => (congrArg Option.isSome (same _ (heap_low u.read.low hi))).trans (has i hi)

theorem works : WorksJoint header ((), (), ()) 0 (fun _ _ => True) (fun _ _ => 4640) none (exactly value) := by
  constructor
  · intro e he
    cases List.mem_singleton.mp he
    refine ⟨?_, ?_⟩
    · intro c hc
      cases List.mem_singleton.mp hc
      decide +kernel
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · decide
      · cases List.mem_singleton.mp ha
        decide
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨askMalloc, askFree, _⟩, exits, _, _, lent, _, library, away, init⟩ := prem
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E [] := heap
  have st : own.Starts [] := (library rfl).2
  have awayFrom : AwayFrom own (header.allAreas 0 s () 4640 m) := away rfl
  have clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q := fun q hit => awayFrom _ List.mem_cons_self q hit
  have stack : StackGiven (32 + 4608) E s := lent (show (4640 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have far_ := noFar (own := own) (s := s) only
  have there : ∃ w, E.code 0x10000060#64 w := exits _ (List.mem_cons_self ..)
  obtain ⟨thereMalloc, _, callMalloc⟩ := askMalloc (show (0x10000040 : BitVec 64) ≠ 0#64 by decide)
  obtain ⟨thereFree, _, callFree⟩ := askFree (show (0x10000070 : BitVec 64) ≠ 0#64 by decide)
  refine HeapRest.ends_exit own start (startSnap s) fun low_ link => ?_
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have acc2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc2 s)
  refine HeapRest.path far_ (Steps.two.path0.body (img := image) l good det s _ (initial s) (stack_scope [] acc0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) acc0.2 (stack_scope [] acc2.1) (FrameSlots.aligned grant 0 (by decide) (loc0 s)) acc2.2) ?_
  obtain ⟨a, a0⟩ := begun (own := own) s
  generalize Steps.two.path0.out image (initial s) = c at a a0 ⊢
  have spOf : ∀ {w}, Mid own s w → w.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 := fun k => k.sp.trans (BitVec.add_zero _)
  -- a call changes nothing of ours: the frame lies outside of what the library may change
  have behind : ∀ {c w : StateSnap} {ch : BitVec 64 → Prop}, Mid own s c → (∀ q, ch q → own.whole q) → AfterHeap 4608 c ch w → Mid own s w := by
    intro c w ch a inside after
    have clear' : ∀ q, ch q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 32 s q := fun q hit frame => clear q (Library.frame_stack (F := 32) (room := 4608) frame) (inside q hit)
    exact ⟨after.sp.trans a.sp, fun j hj lo hi => (after.saved j hj (by omega) (by omega)).trans (a.saved j hj lo hi), after.slot (spOf a) grant (by decide) clear' (by decide) a.fp, after.slot (spOf a) grant (by decide) clear' (by decide) a.lr,
      after.slot (spOf a) grant (by decide) clear' (by decide) a.r19, after.slot (spOf a) grant (by decide) clear' (by decide) a.r20, after.far (F := 32) (spOf a) inside a.far, (after.saved 20 (by decide) (by decide) (by decide)).trans a.count⟩
  have siteM := Library.Site.of (library := targets) (target := 0x10000040) (i := 4) l good (by decide +kernel) thereMalloc (by decide) stack (spOf a) (by decide) (by decide) (by decide)
  have in₀ : own.Within [] := st.within
  refine HeapRest.mallocStays (k := 0) (distance := 0x10000040) (f := malloc.far 0 own s) (c := malloc.contract () header.caller 0 own []) good det siteM rfl rfl rfl rfl rfl
    (by change at' 4 ∈ [0 + BitVec.ofNat 64 0x10000010, 0 + BitVec.ofNat 64 0x10000020]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 32) (spOf a) lq)) heap.tidy in₀ (Says.IsWith.ofAssumption (a := malloc) () header.caller 0 own [])
    (fun v came owed c ch => by
      have here : Steps.two.site image 4 = 0 + BitVec.ofNat 64 0x10000010 := by decide +kernel
      rw [here] at came
      let b := callMalloc .call 0x10000010 (by decide) [] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    a0 ?_ ?_
  · intro v₁ t₁ r₁ w av₁ w0 null _ same after _
    rw [show at' 4 + 4#64 = at' 5 by decide +kernel]
    refine HeapRest.path far_ (Steps.two.path1.body (img := image) l good det t₁ _ w ((CompareValue.cbzX (g := w.g) (r := 0#5) (v := 0#64) (by decide) w0).trans (by decide))) ?_
    refine way_stop l good det there (m := m) ((behind a in₀ after).same rfl rfl fun _ _ _ _ => rfl) (follows₁ av₁) (said₁ null) fun z V _ _ => ?_
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    refine ⟨?_, .refl _, nofun⟩
    simp [Header.news, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, null]
  intro v₁ t₁ r₁ w₁ m₁ av₁ w0 mem₁ new₁ after₁ _
  rw [show at' 4 + 4#64 = at' 5 by decide +kernel]
  have b₁ := behind a in₀ after₁
  have tidy₁ := new₁.tidy heap.tidy
  have in₁ : own.Within [⟨0, v₁, t₁, r₁⟩] := fun q b => in₀ q ((new₁.bytes q).mp b).1
  have asked₁ : Size.of v₁ (.reg 0) = (given s).toNat := congrArg BitVec.toNat av₁
  -- the bytes of the first block are ours
  have pIn : ∀ q, Claim.bytes (arg 64 t₁ 0) (given s).toNat q → Claim.bytes (arg 64 t₁ 0) m₁ q := fun q b => heap_prefix new₁.size.1 b
  have pWhole : ∀ q, Claim.bytes (arg 64 t₁ 0) (given s).toNat q → own.whole q := fun q b => in₀ q (new₁.outOf q (pIn q b))
  have pOut₁ : ∀ q, Claim.bytes (arg 64 t₁ 0) (given s).toNat q → ¬ own.bytes [⟨0, v₁, t₁, r₁⟩] q := fun q b lib => ((new₁.bytes q).mp lib).2 (pIn q b)
  refine HeapRest.path far_ (Steps.two.path2.body (img := image) l good det t₁ _ w₁ ((CompareValue.cbzX (g := w₁.g) (r := 0#5) (v := arg 64 t₁ 0) (by decide) w0).trans (decide_eq_false new₁.some))) ?_
  obtain ⟨d0, d19, dOther⟩ := second w₁
  have viewD : (Steps.two.path2.out image w₁).V = memory t₁ := mem₁
  have dMid : Mid own s (Steps.two.path2.out image w₁) := b₁.same rfl rfl dOther
  generalize Steps.two.path2.out image w₁ = d at d0 d19 dOther viewD dMid ⊢
  have siteN := Library.Site.of (library := targets) (target := 0x10000040) (i := 8) l good (by decide +kernel) thereMalloc (by decide) stack (spOf dMid) (by decide) (by decide) (by decide)
  refine HeapRest.mallocStays (k := 0) (distance := 0x10000040) (f := malloc.far 0 own s) (c := malloc.contract () header.caller 0 own [⟨0, v₁, t₁, r₁⟩]) good det siteN rfl rfl rfl rfl rfl
    (by change at' 8 ∈ [0 + BitVec.ofNat 64 0x10000010, 0 + BitVec.ofNat 64 0x10000020]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 32) (spOf dMid) lq)) tidy₁ in₁ (Says.IsWith.ofAssumption (a := malloc) () header.caller 0 own [⟨0, v₁, t₁, r₁⟩])
    (fun v came owed c ch => by
      have here : Steps.two.site image 8 = 0 + BitVec.ofNat 64 0x10000020 := by decide +kernel
      rw [here] at came
      let b := callMalloc .call 0x10000020 (by decide) [⟨0, v₁, t₁, r₁⟩] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    (d0.trans b₁.count) ?_ ?_
  · intro v₂ t₂ r₂ w av₂ w0' null _ same after stays₂
    rw [show at' 8 + 4#64 = at' 9 by decide +kernel]
    refine HeapRest.path far_ (Steps.two.path3.body (img := image) l good det t₂ _ w ((CompareValue.cbzX (g := w.g) (r := 0#5) (v := 0#64) (by decide) w0').trans (by decide))) ?_
    refine way_stop l good det there (m := m) ((behind dMid in₁ after).same rfl rfl fun _ _ _ _ => rfl) (follows₂ av₁ new₁.some av₂) (said₂ null) fun z V walk view => ?_
    refine tells_one (by simp [Header.news, malloc, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, null, new₁.some, asked₁]) ?_
    refine still_there new₁.usable ((stays₂.weaken fun q b => .inl (pOut₁ q b)).trans (.ofWalks walk)) (V := w.V) (fun i hi => ?_) view
    have here : (d.V (arg 64 t₁ 0 + BitVec.ofNat 64 i)).isSome = true := by rw [viewD]; exact new₁.usable.read.present i hi
    rw [after.same _ (heap_low new₁.usable.read.low hi) here (pOut₁ _ ⟨i, hi, rfl⟩) fun lq => clear _ (Library.lent_in (F := 32) (spOf dMid) lq) (pWhole _ ⟨i, hi, rfl⟩)]
    exact here
  intro v₂ t₂ r₂ w₂ m₂ av₂ w0' mem₂ new₂ after₂ stays₂
  rw [show at' 8 + 4#64 = at' 9 by decide +kernel]
  have b₂ := behind dMid in₁ after₂
  have w19 : w₂.g[19] = arg 64 t₁ 0 := (after₂.saved 19 (by decide) (by decide) (by decide)).trans (d19.trans w0)
  have tidy₂ := new₂.tidy tidy₁
  have in₂ : own.Within [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩] := fun q b => in₁ q ((new₂.bytes q).mp b).1
  have qGiven : own.given [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩] (arg 64 t₂ 0) m₂ := (new₂.given _ _).mpr (.inr ⟨rfl, rfl⟩)
  have apart : arg 64 t₁ 0 ≠ arg 64 t₂ 0 := fun e => new₂.unused tidy₁ m₁ (e ▸ (new₁.given _ _).mpr (.inr ⟨rfl, rfl⟩))
  have pOut₂ : ∀ q, Claim.bytes (arg 64 t₁ 0) (given s).toNat q → ¬ own.bytes [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩] q := fun q b lib => pOut₁ q b ((new₂.bytes q).mp lib).1
  have pNotQ : ∀ q, Claim.bytes (arg 64 t₁ 0) (given s).toNat q → ¬ own.Block [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩] (arg 64 t₂ 0) q := by
    rintro q b ⟨k, g, hit⟩
    exact pOut₁ q b (new₂.outOf q (tidy₂.one _ _ _ g qGiven ▸ hit))
  have has₂ : ∀ i < (given s).toNat, (w₂.V (arg 64 t₁ 0 + BitVec.ofNat 64 i)).isSome = true := by
    intro i hi
    have here : (d.V (arg 64 t₁ 0 + BitVec.ofNat 64 i)).isSome = true := by rw [viewD]; exact new₁.usable.read.present i hi
    rw [after₂.same _ (heap_low new₁.usable.read.low hi) here (pOut₁ _ ⟨i, hi, rfl⟩) fun lq => clear _ (Library.lent_in (F := 32) (spOf dMid) lq) (pWhole _ ⟨i, hi, rfl⟩)]
    exact here
  refine HeapRest.path far_ (Steps.two.path4.body (img := image) l good det t₂ _ w₂ ((CompareValue.cbzX (g := w₂.g) (r := 0#5) (v := arg 64 t₂ 0) (by decide) w0').trans (decide_eq_false new₂.some))) ?_
  have eMid : Mid own s (Steps.two.path4.out image w₂) := b₂.same rfl rfl fun _ _ _ _ => rfl
  have e0 : (Steps.two.path4.out image w₂).g[0] = arg 64 t₂ 0 := w0'
  have e19 : (Steps.two.path4.out image w₂).g[19] = arg 64 t₁ 0 := w19
  have viewE : (Steps.two.path4.out image w₂).V = w₂.V := rfl
  generalize Steps.two.path4.out image w₂ = e at eMid e0 e19 viewE ⊢
  have siteF := Library.Site.of (library := targets) (target := 0x10000070) (i := 10) l good (by decide +kernel) thereFree (by decide) stack (spOf eMid) (by decide) (by decide) (by decide)
  have due : own.Ours [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩] (arg 64 t₂ 0) := ⟨m₂, qGiven, fun q b => in₁ q (new₂.outOf q b)⟩
  refine HeapRest.free (k := 1) (distance := 0x10000070) (f := free.far 0 own s) (c := free.contract () header.caller 0 own [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩]) good det siteF rfl rfl rfl rfl rfl
    (by change at' 10 ∈ [0 + BitVec.ofNat 64 0x10000028]; decide +kernel)
    (fun q lq => clear q (Library.lent_in (F := 32) (spOf eMid) lq)) tidy₂ in₂ (Says.IsWith.ofAssumption (a := free) () header.caller 0 own [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩])
    (fun v came owed c ch => by
      have here : Steps.two.site image 10 = 0 + BitVec.ofNat 64 0x10000028 := by decide +kernel
      rw [here] at came
      let b := callFree .call 0x10000028 (by decide) [⟨0, v₂, t₂, r₂⟩, ⟨0, v₁, t₁, r₁⟩] v came owed c (fun _ => ch)
      exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩)
    e0 (.inr due) ?_
  intro v₃ t₃ r₃ w₃ av₃ _ after₃ stays₃
  rw [show at' 10 + 4#64 = at' 11 by decide +kernel]
  have b₃ := behind eMid (fun q hit => hit.elim (in₂ q) fun ⟨_, b⟩ => tidy₂.block_whole (.inr due) b) after₃
  refine way_back l good det far_ clear grant low_ link b₃ ((after₃.saved 19 (by decide) (by decide) (by decide)).trans e19) (follows₃ rfl (follows₂ av₁ new₁.some av₂)) (said₃ new₂.some) fun z V walk view => ?_
  refine tells_one (by simp [Header.news, malloc, free, Call.new, Call.gone, Outside.handsOut, Outside.takesBack, new₁.some, new₂.some, asked₁, av₃, apart]) ?_
  refine still_there new₁.usable (((stays₂.weaken fun q b => .inl (pOut₁ q b)).trans (stays₃.weaken fun q b => .inl ⟨pOut₂ q b, fun hit => pNotQ q b hit.2⟩)).trans (.ofWalks walk)) (V := w₃.V) (fun i hi => ?_) view
  have here : (e.V (arg 64 t₁ 0 + BitVec.ofNat 64 i)).isSome = true := by rw [viewE]; exact has₂ i hi
  rw [after₃.same _ (heap_low new₁.usable.read.low hi) here (fun hit => hit.elim (pOut₂ _ ⟨i, hi, rfl⟩) fun b => pNotQ _ ⟨i, hi, rfl⟩ b.2) fun lq => clear _ (Library.lent_in (F := 32) (spOf eMid) lq) (pWhole _ ⟨i, hi, rfl⟩)]
  exact here
end CertiFFI.Card.Tests.JointClaim.TwoBlocks
end
