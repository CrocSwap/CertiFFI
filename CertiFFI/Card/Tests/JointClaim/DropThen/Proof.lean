/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.DropThen.Goal
import CertiFFI.Card.Entry.CallSafety.LibraryHeap
import CertiFFI.Card.Entry.CallSafety.JointHeapLand
import CertiFFI.Card.Entry.CallSafety.JointSystemOwn
import CertiFFI.Card.Entry.CallSafety.TransferOps

noncomputable section
namespace CertiFFI.Card.Tests.DropThen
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


variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan} {base : BitVec 64}
abbrev old (s : State) := arg 64 s 0
abbrev input (s : State) := arg 64 s 2
abbrev blocks (s : State) : List (BitVec 64 × Nat) := blockAt 1 (some (old s)) ++ []
theorem no_block {s : State} (z : old s = 0#64) : blocks s = [] := by simp [blocks, blockAt, z]
theorem one_block {s : State} (z : old s ≠ 0#64) : blocks s = [(old s, 1)] := by simp [blocks, blockAt, z]
theorem gone_same (s : State) : (if old s = 0#64 then [] else [old s]) = (blocks s).map (·.1) := by
  by_cases z : old s = 0#64
  · rw [no_block z, ite_eq_left z]; rfl
  · rw [one_block z, ite_eq_right z]; rfl
abbrev calls (base : BitVec 64) (s : State) (own : Own) := [free.far base own s]
abbrev touch (base : BitVec 64) (s : State) (m : header.Held) :=
  header.scope (header.allAreas base s () 4640 m ++ []) (blocks s)
abbrev low (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32

theorem addresses (base : BitVec 64) (small : base.toNat < 2^54) :
    target base ≠ 0#64 ∧ Low [mainCode base, twiceCode base] ∧
    Through.Apart (target base) [mainCode base, twiceCode base] := by
  have plus (d : Nat) (hd : d < 2^32) :
      (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show d < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have f := plus 0x100001d0 (by decide)
  have a : (Layout.pc (mainCode base).pc listing 0).toNat = base.toNat + 0x10000100 := by
    change (base + 0x10000100#64 + 0#64 + 0#64).toNat = _
    rw [BitVec.add_zero, BitVec.add_zero]
    exact plus _ (by decide)
  have b : (Layout.pc (twiceCode base).pc Twice.listing 0).toNat = base.toNat + 0x100000f0 := by
    change (base + 0x100000f0#64 + 0#64 + 0#64).toNat = _
    rw [BitVec.add_zero, BitVec.add_zero]
    exact plus _ (by decide)
  refine ⟨fun e => ?_, ?_, ?_⟩
  · change (base + BitVec.ofNat 64 0x100001d0) = 0#64 at e
    rw [e] at f
    change 0 = base.toNat + 0x100001d0 at f
    omega
  · intro c mc
    rcases List.mem_cons.mp mc with rfl | mc
    · change (Layout.pc (mainCode base).pc listing 0).toNat + 4 * 11 ≤ _
      omega
    · obtain rfl := List.mem_singleton.mp mc
      change (Layout.pc (twiceCode base).pc Twice.listing 0).toNat + 4 * 2 ≤ _
      omega
  · intro c mc
    right
    unfold target
    rcases List.mem_cons.mp mc with rfl | mc
    · change (Layout.pc (mainCode base).pc listing 0).toNat + 4 * 11 ≤ _
      omega
    · obtain rfl := List.mem_singleton.mp mc
      change (Layout.pc (twiceCode base).pc Twice.listing 0).toNat + 4 * 2 ≤ _
      omega

theorem relocated (b : BitVec 64) (i d : Nat)
    (ok : Layout.callOK 0x10000100 listing i (BitVec.ofNat 64 d) = true) :
    Layout.callOK (img b).drop_thenPC listing i (b + BitVec.ofNat 64 d) = true := by
  unfold Layout.callOK at *
  cases eq : listing.op i <;> simp [eq] at ok ⊢
  exact ⟨ok.1, by simp [Table.destination, Layout.pc, BitVec.add_assoc] at ok ⊢; rw [ok.2]⟩

theorem arg_of (v : State) (r : Nat) (h : r < 31) : arg 64 v r = v.regs.gpr[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [arg, Claim.reg, h, hi]

theorem stack_scope (clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q)
    (ours : old s = 0#64 ∨ own.Ours [] (old s)) (tidy : own.Tidy []) (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (low s) 32) p n a) :
    CertiFFI.Card.Interrupt.SpanAt (touch base s m h) p n a := by
  refine ⟨span.low, span.aligned, fun i hi => ?_⟩
  have stk := Library.frame_stack (s := s) (F := 32) (room := 4608) (span.covers i hi)
  refine .inl ⟨⟨_, List.mem_append_left _ List.mem_cons_self, stk⟩, ?_⟩
  rintro ⟨b,mem,j,hj,eq⟩
  have mem : b ∈ blocks s := mem
  by_cases z : old s = 0#64
  · rw [no_block z] at mem; cases mem
  rw [one_block z] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨k,g,whole⟩ := ours.resolve_left z
  have pos := (tidy.pos _ _ g).2
  exact clear _ stk (whole _ ⟨j, by change j < 1 at hj; omega, eq⟩)


abbrev Goal (base : BitVec 64) (E : Env) (s : State) (m : header.Held) (own : Own) (h : History) (t : State) : Prop :=
  (true = true → header.Follows base own E (exactly value) s m h) ∧
  ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives base E s t e) ∧
    header.Holds base s own m 4640 (header.allAreas base s () 4640 m ++ []) (blocks s) h t e

/-- The stack slots and unaffected registers shared by both halves. -/
structure Mid (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = low s + BitVec.ofNat 64 0
  saved : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  fp : Saved.Spill w.V (low s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill w.V (low s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  r19 : Saved.Spill w.V (low s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  r20 : Saved.Spill w.V (low s + BitVec.ofNat 64 24) 8 s.regs.gpr[20]
  far : ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack 4640 s q → w.V q = memory s q

theorem Mid.same {w z : StateSnap} (k : Mid own s w) (sp : z.sp = w.sp) (view : z.V = w.V)
    (regs : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → z.g[j] = w.g[j]) : Mid own s z :=
  ⟨sp.trans k.sp, fun j hj lo hi => (regs j hj lo hi).trans (k.saved j hj lo hi),
    by rw [view]; exact k.fp, by rw [view]; exact k.lr, by rw [view]; exact k.r19,
    by rw [view]; exact k.r20, by rw [view]; exact k.far⟩

theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = low s + BitVec.ofNat 64 0 := FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)
theorem loc2 (base : BitVec 64) (s : State) : (Steps.drop_then.path0.after1 (img base) (initial s)).sp + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 16 := FrameSlots.move (loc0 s) (by decide +kernel)
theorem first_regs (base : BitVec 64) (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) : (Steps.drop_then.path0.after1 (img base) (initial s)).g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  exact Vector.getElem_setIfInBounds_ne _ (by omega)
/-- The two stores write into the frame of 32 bytes and nowhere else. -/
theorem framed (base : BitVec 64) (s : State) : Versions.Effect (memory s) (Steps.drop_then.path0.out (img base) (initial s)).V (low s) 32 := by
  have one : Versions.Effect (memory s) (Steps.drop_then.path0.after1 (img base) (initial s)).V (low s) 32 := by
    simp only [Steps.drop_then.path0.after1, Steps.drop_then.path0.after0, ByteAccess.savePair]
    exact FrameSlots.effect (j := 0) (size := 16) (V := memory s) (fun _ _ => rfl) (n := 32) (by decide) (by decide) (loc0 s) _
  simp only [Steps.drop_then.path0.out, Steps.drop_then.path0.after4, Steps.drop_then.path0.after3, Steps.drop_then.path0.after2]
  exact FrameSlots.effect (j := 16) (size := 16) one (n := 32) (by decide) (by decide) (loc2 base s) _
abbrev mvX (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) :=
  g.setIfInBounds rd.toNat (LogicalShift.result .LogicalOp_ORR false
    (LogicalShift.Orr.operands ⟨1,0,rm,0,31,rd⟩) (KitL1.onGpr g)).1

theorem moves (g : Vector (BitVec 64) 31) :
    mvX (mvX g 2 20) 1 19 = (g.setIfInBounds 20 g[2]).setIfInBounds 19 g[1] := by
  have mv (g' : Vector (BitVec 64) 31) (r d : BitVec 5) (h : r.toNat < 31) :
      mvX g' r d = g'.setIfInBounds d.toNat g'[r.toNat] := by
    unfold mvX
    rw [Transfer.copyX _ _ _ h]
  rw [mv _ 1 19 (by decide), mv _ 2 20 (by decide)]
  change (g.setIfInBounds 20 g[2]).setIfInBounds 19 ((g.setIfInBounds 20 g[2])[1]) = _
  simp

theorem frameRegs (base : BitVec 64) (s : State) :
    let z := Steps.drop_then.path0.after1 (img base) (initial s)
    (Steps.drop_then.path0.out (img base) (initial s)).g =
      (z.g.setIfInBounds 20 z.g[2]).setIfInBounds 19 z.g[1] :=
  moves (Steps.drop_then.path0.after1 (img base) (initial s)).g

theorem begun (base : BitVec 64) (s : State) :
    let w := Steps.drop_then.path0.out (img base) (initial s)
    Mid own s w ∧ w.g[0] = old s ∧ w.g[19] = arg 64 s 1 ∧ w.g[20] = input s := by
  have val := frameRegs base s
  dsimp only at val
  dsimp only
  have one := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) (loc0 s)
  have two := FrameSlots.storePair (V := (Steps.drop_then.path0.after1 (img base) (initial s)).V) (Versions.storeReg (Steps.drop_then.path0.after1 (img base) (initial s)).g 19 (by decide)) (Versions.storeReg (Steps.drop_then.path0.after1 (img base) (initial s)).g 20 (by decide)) (loc2 base s)
  refine ⟨⟨loc0 s, ?_, ?_, ?_, ?_, ?_, fun q _ _ _ stk => Library.outside_frame (room := 4608) (F := 32) (s := s) (framed base s) q stk⟩, ?_, ?_, ?_⟩
  · intro j hj lo hi
    rw [val, Vector.getElem_setIfInBounds_ne _ (by omega), Vector.getElem_setIfInBounds_ne _ (by omega)]
    exact first_regs base s j hj (by omega)
  · simp only [Steps.drop_then.path0.out, Steps.drop_then.path0.after4, Steps.drop_then.path0.after3, Steps.drop_then.path0.after2]
    exact FrameSlots.carry (V := (Steps.drop_then.path0.after1 (img base) (initial s)).V) (j := 16) (size := 16) one.1 (.inl (by decide)) (by decide) (loc2 base s) _
  · simp only [Steps.drop_then.path0.out, Steps.drop_then.path0.after4, Steps.drop_then.path0.after3, Steps.drop_then.path0.after2]
    exact FrameSlots.carry (V := (Steps.drop_then.path0.after1 (img base) (initial s)).V) (j := 16) (size := 16) one.2 (.inl (by decide)) (by decide) (loc2 base s) _
  · exact first_regs base s 19 (by decide) (by decide) ▸ two.1
  · exact first_regs base s 20 (by decide) (by decide) ▸ two.2
  · rw [val]
    simp [old, first_regs base s 0 (by decide) (by decide), arg_of s 0 (by decide)]
  · rw [val]
    simp [first_regs base s 1 (by decide) (by decide), arg_of s 1 (by decide)]
  · rw [val]
    simp [input, first_regs base s 2 (by decide) (by decide), arg_of s 2 (by decide)]

theorem asks {v : State} (asked : arg 64 v 0 = old s) : Known.free.Asks v [some (old s)] := by
  refine ⟨rfl, ?_⟩
  intro r x hit
  rcases r with _ | r
  · obtain rfl : old s = x := Option.some.inj (Option.some.inj hit)
    exact asked
  · cases hit
theorem follows₁ {v t : State} {r : Dealt} (asked : arg 64 v 0 = old s) : header.Follows base own E (exactly value) s m [⟨0, v, t, r⟩] :=
  ⟨trivial, fun _ => ⟨⟨0, Nat.zero_lt_one⟩, [some (old s)], rfl, rfl, asks asked⟩⟩

theorem returned {v t : State} {r : Dealt} (asked : arg 64 v 0 = old s) :
    header.still (blocks s) [⟨0, v, t, r⟩] = [] ∧
    header.gone (blocks s) [⟨0, v, t, r⟩] = blocks s := by
  by_cases z : old s = 0#64
  · rw [no_block z]; exact ⟨rfl, rfl⟩
  have took : header.took [⟨0, v, t, r⟩] = [old s] := by
    change (if arg 64 v 0 = 0 then [] else [arg 64 v 0]) ++ [] = _
    have ne : old s ≠ 0 := z
    rw [asked, ite_eq_right ne, List.append_nil]
  rw [one_block z]
  simp [Header.still, Header.gone, took]

abbrev finalSnap (base : BitVec 64) (s : State) (w : StateSnap) :=
  Steps.drop_then.path2.out (img base) w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]

theorem lastRegs (base : BitVec 64) {w : StateSnap} (k : Mid own s w) :
    (finalSnap base s w).g[0] = w.g[0] ∧
    ∀ j (hj : j < 31), 19 ≤ j → (finalSnap base s w).g[j] = s.regs.gpr[j] := by
  have val : (finalSnap base s w).g =
      (((w.g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 20 s.regs.gpr[20]).setIfInBounds
        29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := rfl
  refine ⟨by rw [val]; simp, fun j hj lo => ?_⟩
  rw [val]
  by_cases h19 : j = 19; · subst j; simp
  by_cases h20 : j = 20; · subst j; simp
  by_cases h29 : j = 29; · subst j; simp
  by_cases h30 : j = 30; · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact k.saved j hj (by omega) (by omega)

theorem restore {v t : State} {r : Dealt} {w : StateSnap}
    (l : Steps.drop_then.Loaded (img base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (apart : NoFar plan (calls base s own)) (clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q)
    (grant : ByteBudget E s (low s) 32) (low_ : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (ours : old s = 0#64 ∨ own.Ours [] (old s)) (tidy : own.Tidy [])
    (asked : arg 64 v 0 = old s) (k : Mid own s w) (x0 : w.g[0] = 2#64 * input s) :
    HeapRest plan E (touch base s m) (calls base s own) own (Goal base E s m own)
      s t [⟨0, v, t, r⟩] (pc base 8) w := by
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack (F := 32) (room := 4608) b)) ?_
  intro grant'
  have at16 : w.sp + BitVec.ofInt 64 16 = low s + BitVec.ofNat 64 16 := FrameSlots.move k.sp (by decide +kernel)
  have acc := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) k.sp
  have acc16 := FrameSlots.grantAt grant' 16 16 8 (by decide) (by decide) (by decide) at16
  refine HeapRest.path apart (Steps.drop_then.path2.body (img := img base) l good det t _ w
    s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    (stack_scope clear ours tidy _ acc16.1) (FrameSlots.aligned grant' 0 (by decide) k.sp)
    (FrameSlots.readPair grant' (by decide) at16 k.r19 k.r20)
    (stack_scope clear ours tidy _ acc.1) (FrameSlots.aligned grant' 0 (by decide) k.sp)
    (FrameSlots.readPair grant' (by decide) k.sp k.fp k.lr)) ?_
  let e := finalSnap base s w
  have spE : e.sp = s.regs.SP_EL0 := (FrameSlots.move (m := 32) k.sp (by decide +kernel)).trans (FrameSlots.top _ _).symm
  obtain ⟨ans,regs⟩ := lastRegs base k
  let V : Bytes := fun q => @ite _ (KitMem.Untagged q) (Classical.propDecidable _) (w.V q) (memory s q)
  have inV : ∀ q, KitMem.Untagged q → V q = w.V q := fun q lo => by simp only [V, ite_eq_left lo]
  obtain ⟨still,gone⟩ := returned (t := t) (r := r) asked
  refine HeapRest.finish good det (Layout.checkedRet l (i := 10) (by decide +kernel)) low_
    ((regs 30 (by decide) (by decide)).trans link) ?_
  intro z stop floats stays snap
  refine ⟨fun _ => follows₁ asked, .returns ⟨2#64 * input s, (), nothing, []⟩ [] (if old s = 0#64 then [] else [old s]),
    rfl, fun _ => ⟨stop, floats⟩, e.g, V, ?_, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ?_⟩
  · unfold Header.Tells
    rw [gone]
    exact ⟨List.Perm.refl [], List.Perm.of_eq (gone_same s), nofun⟩
  · rw [still]
    exact ⟨stays.trans (.ofWalks snap.1), snap.2.1, snap.2.2.1.trans spE, trivial,
      fun q lo => (snap.2.2.2.2 q lo).trans (inV q lo).symm⟩
  · exact fun j hj ge n18 => regs j hj (by have : (18 : Nat) ≤ j := ge; have : j ≠ 18 := fun e => absurd (n18 e) (by decide); omega)
  · show reg 64 e.g 0 = _
    simp only [reg]
    exact ans.trans x0
  · rw [still]
    intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [inV q lo]
      exact k.far q lo has (fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb)
        (fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk)
    · exact ite_eq_right lo
  · rw [gone]
    by_cases z : old s = 0#64
    · rw [no_block z]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    · rw [one_block z]
      exact ⟨V, fun _ _ => rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- At the cut the continuation supplies a run with landing places enabled. -/
abbrev Cut (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (m : header.Held)
    (own : Own) (h : History) (u : State) : Prop :=
  u.regs._PC ≠ E.ret ∧ Sure false plan (fun _ => E) (touch base s m) (calls base s own)
    [base + BitVec.ofNat 64 0x100000f0] s.regs.SP_EL0 (Goal base E s m own) h u

theorem works (base : BitVec 64) (small : base.toNat < 2^54) (zero : base = 0) :
    WorksJoint header ((), ()) base (fun _ _ => True) (fun _ _ => 4640) none (exactly value) (handedAt header places) := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded good det start own hid m hs prem
  have loaded : Claim.Loaded plan E [mainCode base, twiceCode base] := by
    subst zero
    rw [main_zero, twice_zero]
    exact loaded
  obtain ⟨l, known⟩ := loaded
  obtain ⟨_, ⟨askFree, _⟩, _, ⟨_, points, _⟩, _, lent, _, library, away, init, landing⟩ := prem
  obtain ⟨heap, only⟩ := init rfl
  have only : OnlyThese plan [mainCode base, twiceCode base] := by
    subst zero
    rw [main_zero, twice_zero]
    exact only
  have start : At E (Layout.pc (mainCode base).pc (mainCode base).text 0) s := by
    subst zero
    rw [main_zero]
    exact start
  have heap : HeapGiven own E (blocks s) := heap
  have st : own.Starts (blocks s) := (library rfl).2
  have ours : old s = 0#64 ∨ own.Ours [] (old s) := by
    by_cases z : old s = 0#64
    · exact .inl z
    · exact .inr ((heap.accounted st).ours (n := 1) (by rw [one_block z]; exact List.mem_cons_self))
  have clear : ∀ q, Library.Stack 4640 s q → ¬ own.whole q := by
    intro q hit
    have apart_ := away rfl
    by_cases z : old s = 0#64
    · rw [show hs = [] from no_block z] at apart_
      exact apart_ _ List.mem_cons_self q hit
    · rw [show hs = [(old s, 1)] from one_block z] at apart_
      exact apart_.1 _ List.mem_cons_self q hit
  have stack : StackGiven (32 + 4608) E s := lent (show (4640 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  obtain ⟨nonzero, fits, separated⟩ := addresses base small
  obtain ⟨there, _, callFree⟩ := askFree nonzero
  have apart : NoFar plan (calls base s own) := NoFar.of only fits (by
    intro f mem
    obtain rfl := List.mem_singleton.mp mem
    exact separated)
  have point : arg 64 s 1 = base + BitVec.ofNat 64 0x100000f0 := points _ (List.mem_cons_self ..)
  intro _ _ _ _ low_ link
  let cut := Cut base plan E s m own
  suffices pre : HeapRest plan E (touch base s m) (calls base s own) own
      (fun h u => Goal base E s m own h u ∨ cut h u) s s [] (pc base 0) (initial s) from
    (Sure.cut (lands := [base + BitVec.ofNat 64 0x100000f0]) (Done := Goal base E s m own)
      (Cut := cut) (pre.start start (startSnap s)) (fun _ _ k => k.1) (fun _ _ k => k.2)).mono
        fun _ _ ok => ⟨nofun, ok⟩
  have acc0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have acc2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc2 base s)
  refine HeapRest.path apart (Steps.drop_then.path0.body (img := img base) l good det s _ (initial s)
    (stack_scope clear ours heap.tidy [] acc0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) acc0.2
    (stack_scope clear ours heap.tidy [] acc2.1) (FrameSlots.aligned grant 0 (by decide) (loc0 s)) acc2.2) ?_
  obtain ⟨a, a0, a19, a20⟩ := begun (own := own) base s
  generalize Steps.drop_then.path0.out (img base) (initial s) = c at a a0 a19 a20 ⊢
  have sp : c.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 := a.sp.trans (BitVec.add_zero _)
  have site := Library.Site.of (F := 32) (room := 4608) (out := c) (library := [target base]) (target := target base) (i := 5) l good
    (relocated base 5 0x100001d0 (by decide +kernel)) there (List.mem_cons_self ..)
    stack sp (by decide) (by decide) (by decide)
  let ctr := free.contract () header.caller base own []
  refine HeapRest.callStays (k := 0) (distance := 0x100001d0) (f := free.far base own s) (c := ctr)
    good det site rfl rfl rfl rfl (List.mem_singleton.mpr (callPC base))
    (fun q lq => clear q (Library.lent_in (F := 32) sp lq)) heap.tidy st.within ?_ ?_ ?_
  · intro v came owed due ch
    change Comes _ _ _ _ _ _ _ (pc base 5) _ _ _ at came
    rw [callPC] at came
    let b := callFree .call 0x10000114 (by decide) [] v came owed due (fun _ => ch)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro v ent
    have av : arg 64 v 0 = old s := (ent.regs.regs 0 (by decide) (by decide)).trans a0
    have due : own.OwesBlock [] v free.outside := by
      show arg 64 v 0 = 0 ∨ own.Ours [] (arg 64 v 0)
      rw [av]
      exact ours
    exact ⟨⟨trivial, due⟩, due, fun _ hit => hit.elim Or.inl (fun b => .inr (.inl b))⟩
  intro v t r w ent gives _ _ _ after _
  have asked : arg 64 v 0 = old s := (ent.regs.regs 0 (by decide) (by decide)).trans a0
  have inside : ∀ q, ctr.Changes v q → own.whole q := by
    intro q hit
    rcases hit with lib | taken
    · exact st.within q lib
    · have due : own.Ours [] (arg 64 v 0) := by
        have some_ := taken.1
        rw [asked] at some_ ⊢
        exact ours.resolve_left some_
      exact heap.tidy.block_whole (.inr due) taken.2
  have clear' : ∀ q, ctr.Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 32 s q :=
    fun q hit frame => clear q (Library.frame_stack (F := 32) (room := 4608) frame) (inside q hit)
  have k : Mid own s w := ⟨after.sp.trans a.sp, fun j hj lo hi =>
    (after.saved j hj (by omega) (by omega)).trans (a.saved j hj lo hi),
    after.slot sp grant (by decide) clear' (by decide) a.fp, after.slot sp grant (by decide) clear' (by decide) a.lr,
    after.slot sp grant (by decide) clear' (by decide) a.r19, after.slot sp grant (by decide) clear' (by decide) a.r20,
    after.far (F := 32) sp inside a.far⟩
  have x19 : w.g[19] = dest base := (after.saved 19 (by decide) (by decide) (by decide)).trans
    (a19.trans (point.trans (aim base).symm))
  have x20 := (after.saved 20 (by decide) (by decide) (by decide)).trans a20
  rw [show Steps.drop_then.site (img base) 5 + 4#64 = pc base 6 from nextPC base 5]
  refine HeapRest.path apart (Steps.drop_then.path1.body (img := img base) l good det t _ w) ?_
  let z := Steps.drop_then.path1.out (img base) w
  have zg : z.g = w.g.setIfInBounds 0 w.g[20] := by
    unfold z Steps.drop_then.path1.out Steps.drop_then.path1.after6
    rw [Transfer.copyX _ _ _ (by decide)] <;> rfl
  have holds : z.g[19] = dest base := by rw [zg]; simpa using x19
  refine HeapRest.stop (Cut := cut) (Done := Goal base E s m own) ?_
  intro u before
  refine ⟨before.away good, ?_⟩
  have named : dest base ∈ [base + BitVec.ofNat 64 0x100000f0] := List.mem_singleton.mpr (aim base)
  refine before.landBlr (target := dest base) (Done := Goal base E s m own) (Cut := cut) (rn := 19#5) good det apart (l.code 7 (show 7 < 11 by decide))
    (l.planAt 7 (show 7 < 11 by decide)) ⟨_, known.code 0 (show 0 < 2 by decide)⟩ (by decide) holds named ?_
    (fun _ _ h => h.1) (fun _ _ h => h.2) ?_
  · rw [aim]
    have pages : PagesStay (.system (.takes 0)) base [0x100000f0] v t True := gives.2.2
    exact PagesStay.over pages (List.mem_cons_self ..) ent.snap.1 (landing _ List.mem_cons_self)
  let b : StateSnap := { z with g := z.g.set 30 (pc base 7 + 4#64) (by decide), fl := none }
  refine HeapRest.path apart (Twice.Steps.twice.path0.body (img := helper base) known good det t _ b) ?_
  let d := Twice.Steps.twice.path0.out (helper base) b
  have dg : ∀ j (hj : j < 31), j ≠ 0 → d.g[j] = b.g[j] := by
    intro j hj ne
    change (b.g.setIfInBounds 0 _)[j] = _
    exact Vector.getElem_setIfInBounds_ne _ (by omega)
  have bg : ∀ j (hj : j < 31), j ≠ 30 → b.g[j] = z.g[j] :=
    fun j hj ne => Vector.getElem_set_ne (by decide) hj (by omega)
  have lr : d.g[30] = pc base 8 := (dg 30 (by decide) (by decide)).trans
    ((Vector.getElem_set_self ..).trans (nextPC base 7))
  have ans : d.g[0] = 2#64 * input s := by
    rw [show d.g[0] = _ from twice_result (helper base) b, bg 0 (by decide) (by decide), zg]
    simp [x20]
  have kept : Mid own s d := k.same rfl rfl fun j hj lo hi => by
    rw [dg j hj (by omega), bg j hj (by omega), zg, Vector.getElem_setIfInBounds_ne _ (by omega)]
  refine HeapRest.retOwn (target := pc base 8) apart good det (Layout.checkedRet known (i := 1) (by decide +kernel))
    ⟨_, l.code 8 (show 8 < 11 by decide)⟩ lr ?_
  intro last prev here snap
  exact (restore (m := m) (t := t) (r := r) (base := base) l good det apart clear grant low_ link
    ours heap.tidy asked kept ans last prev here snap).mono fun _ _ ok => .inl ok

end CertiFFI.Card.Tests.DropThen
end
