/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointHeapRules
import CertiFFI.Card.Entry.CallSafety.JointHanded
import CertiFFI.Card.Entry.CallSafety.JointHeapTail
import CertiFFI.Card.Entry.CallSafety.AnywhereCalls
import CertiFFI.Card.Tests.JointClaim.DropPairJump.Paths
import CertiFFI.Card.Tests.JointClaim.DropPairJump.Code
/-! Our own example: `struct pair { char *text; size_t length; }; void drop_pair(struct pair *p) { free(p->text); free(p); }`. Compiled by gcc -O2: `free(p->text)` is a call through the stub of `free`, and `free(p)` as the last line is a JUMP to it, so `free` returns to our caller. Here x30 and x19 have come back from the stack before the jump. Linux may load the file at any address. CONDITIONAL on `free`: assumed, not proved. After the proof for a fixed address by SHAPES. -/
noncomputable section
namespace CertiFFI.Card.Tests.DropPairJump
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
def free : Assumption := { entry := .at_ 0x4f0, room := 4608, calls := [0x604], jumps := [0x614], outside := .system (.takes 0), says := .library .free }
/-- x0: a pair; its first 8 bytes are the address of the text, or NULL. -/
abbrev header : Header :=
  { code, blocks := [⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩], assumed := [free], free18 := true, kept := 18, answer := .void }
def text (m : header.Held) : BitVec 64 := m.blocks.1.1[0]
/-- The caller hands over the pair, and the text if there is one. How long the text's block is, nobody has to know: at least 0 bytes. In words: the block at x0 (16 bytes), and the block at the pointer in the first 8 bytes of the pair. -/
abbrev places : List (Place × Nat) := [(.reg 0, 16), (.stored (.reg 0) 0, 0)]
/-- The same list written out, for the proof. It differs only for x0 = NULL, and there the claim says nothing: see `handed_same`. -/
def handed (x : header.Seen) (m : header.Held) : List (BitVec 64 × Nat) := (x.x 0, 16) :: if text m = 0#64 then [] else [(text m, 0)]
def ending (gone : List (BitVec 64)) : End header := .returns ⟨(), (), ⟨((), ()), (), (), (), (), ()⟩, []⟩ [] gone
/-- Both blocks were given back. -/
def value (x : header.Seen) (m : header.Held) : End header := ending (x.x 0 :: if text m = 0#64 then [] else [text m])
def Statement (v : header.Seen → header.Held → End header) : Prop :=
  CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => ((), ())) [] [] (fun _ _ => True) (fun _ _ => 4640) 4640 none (fun _ => exactly v) (handedAt header places)
theorem header_sound : header.sound 4640 = true := by decide +kernel
theorem places_sound : handedSound header.blocks places = true := by decide +kernel
theorem handed_same {x : header.Seen} {m : header.Held} (nz : x.x 0 ≠ 0#64) : handedAt header places x m = handed x m := by
  have field : pointerIn header.blocks x.x m.blocks (.stored (.reg 0) 0) = some (text m) := by
    exact congrArg some (BitVec.setWidth_eq (text m))
  show blockAt 16 (some (x.x 0)) ++ (blockAt 0 (pointerIn header.blocks x.x m.blocks (.stored (.reg 0) 0)) ++ []) = _
  rw [field, List.append_nil]
  simp only [blockAt, ite_eq_right nz]
  rfl
theorem gone_same (x : header.Seen) (m : header.Held) : (handed x m).map (·.1) = x.x 0 :: if text m = 0#64 then [] else [text m] := by
  unfold handed
  split <;> rfl

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open Steps.drop_pair
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev pair (s : State) := arg 64 s 0
abbrev blocks (s : State) (m : header.Held) := handed (header.seen s) m
abbrev calls (base : BitVec 64) (s : State) (own : Own) := [Assumption.far base own s free]
abbrev touch (base : BitVec 64) (s : State) (m : header.Held) :=
  header.scope (header.allAreas base s () 4640 m ++ []) (blocks s m)

variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan} {base : BitVec 64}
/-- Where the stub of `free` stands, for this load address. -/
abbrev stub (base : BitVec 64) : BitVec 64 := base + BitVec.ofNat 64 0x4f0
theorem stub_some (low : base.toNat < 2^54) : stub base ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
  omega
theorem pc_at (base : BitVec 64) (i : Nat) : Layout.pc (code base).pc (code base).text i = base + Layout.pc 0x5f0#64 listing i := SignedCall.pc_shift base 0x5f0#64 listing i
theorem pc_next (base : BitVec 64) (i : Nat) (ok : Layout.pc 0x5f0#64 listing i + 4#64 = Layout.pc 0x5f0#64 listing (i + 1)) :
    Layout.pc (code base).pc (code base).text i + 4#64 = Layout.pc (code base).pc (code base).text (i + 1) := by
  rw [pc_at, pc_at, BitVec.add_assoc, ok]
theorem calls_free (base : BitVec 64) (i : Nat) (ok : Layout.callOK 0x5f0#64 listing i 0x4f0#64 = true) : Layout.callOK (code base).pc listing i (stub base) = true :=
  (SignedCall.callOK_shift base 0x5f0#64 listing i 0x4f0#64).trans ok
/-- The same for the last jump. -/
theorem jump_free (base : BitVec 64) (i : Nat) (ok : KnownCall.tailOK 0x5f0#64 listing i 0x4f0#64 = true) : KnownCall.tailOK (code base).pc listing i (stub base) = true := by
  refine Eq.trans ?_ ok
  show KnownCall.tailOK (base + 0x5f0#64) listing i (base + 0x4f0#64) = _
  unfold KnownCall.tailOK
  congr 1
  cases listing.op i <;> try rfl
  dsimp only
  rw [SignedCall.pc_shift, SignedCall.destination_shift]
  exact decide_eq_decide.mpr (BitVec.add_right_inj base)

theorem noFar (only : OnlyThese plan [code base]) : NoFar plan (calls base s own) := by
  intro f mf x row
  obtain rfl := List.mem_singleton.mp mf
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  obtain rfl := List.mem_singleton.mp mc
  have outside : ∀ i : Fin listing.count, (0x4f0#64) ≠ Layout.pc 0x5f0#64 listing i := by
    decide +kernel
  have e : base + 0x4f0#64 = Layout.pc (code base).pc (code base).text i := e
  rw [pc_at] at e
  exact outside ⟨i, hi⟩ ((BitVec.add_right_inj base).mp e)

theorem pair_mem : (pair s, 16) ∈ blocks s m := List.mem_cons_self

theorem text_due (heap : HeapGiven own E (blocks s m)) (st : own.Starts (blocks s m)) :
    text m = 0 ∨ own.Ours [] (text m) := by
  by_cases zero : text m = 0#64
  · exact .inl zero
  · refine .inr ((heap.accounted st).ours (n := 0) ?_)
    unfold blocks handed
    rw [ite_eq_right zero]
    exact List.mem_cons_of_mem _ List.mem_cons_self

theorem pair_after {c : Call} (heap : HeapGiven own E (blocks s m)) (st : own.Starts (blocks s m))
    (first : arg 64 c.first 0 = text m)
    (go : own.GoesOn [] c (.system (.takes 0))) : own.Ours [c] (pair s) := by
  obtain ⟨j, g, all⟩ := (heap.accounted st).ours pair_mem
  refine ⟨j, ?_, all⟩
  by_cases zero : arg 64 c.first 0 = 0
  · exact ((go.1 zero).2 _ _).mpr g
  · refine ((go.2 zero).2 _ _).mpr ⟨g, ?_⟩
    have once := heap.once
    have nz : text m ≠ 0#64 := first ▸ zero
    unfold blocks handed at once
    rw [ite_eq_right nz, List.map_cons, List.nodup_cons] at once
    rw [first]
    exact fun e => once.1 (List.mem_singleton.mpr e)

theorem both_gone {r₁ r₂ : Dealt} {v t u d : State} (first : arg 64 v 0 = text m)
    (second : arg 64 u 0 = pair s) (nz : pair s ≠ 0#64) :
    let h : History := [⟨0,u,d,r₂⟩, ⟨0,v,t,r₁⟩]
    header.news h = [] ∧ header.still (blocks s m) h = [] ∧ header.gone (blocks s m) h = blocks s m := by
  have e : (header.seen s).x 0 = pair s := rfl
  by_cases zero : text m = 0#64
  · simp [Header.news, Header.still, Header.gone, Header.took, blocks, handed, e,
      header, free, Call.gone, Call.new, Outside.takesBack, Outside.handsOut, first, second, nz, zero]
  · 
    simp [Header.news, Header.still, Header.gone, Header.took, blocks, handed, e,
      header, free, Call.gone, Call.new, Outside.takesBack, Outside.handsOut, first, second, nz, zero]

abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev entryOut (base : BitVec 64) (s : State) (m : header.Held) := path0.out (image base) (initial s) (text m)

theorem saved19 (s : State) :
    (path0.after1 (image base) (initial s)).g[19] = s.regs.gpr[19] := by
  change (s.regs.gpr.setIfInBounds 29 _)[19] = _
  simp

theorem pair_addr (s : State) :
    baseOf (path0.after3 (image base) (initial s)).g (path0.after3 (image base) (initial s)).sp 0 +
      BitVec.ofInt 64 0 = pair s := by
  change (((s.regs.gpr.setIfInBounds 29 _).setIfInBounds 19 _)[0]) + 0#64 = s.regs.gpr[0]
  simp

theorem entry_regs (s : State) (m : header.Held) :
    (entryOut base s m).g[0] = text m ∧ (entryOut base s m).g[19] = pair s ∧
      ∀ j (hj : j < 31), 20 ≤ j → j < 29 → (entryOut base s m).g[j] = s.regs.gpr[j] := by
  have val : (entryOut base s m).g =
      (((path0.after1 (image base) (initial s)).g.setIfInBounds 19
        (path0.after1 (image base) (initial s)).g[0]).setIfInBounds 0 (text m)) := by
    unfold entryOut path0.out path0.after4 path0.after3
    rw [Transfer.copyX _ _ _ (by decide), Transfer.loadX]
    rfl
  rw [val]
  have prev : ∀ j (hj : j < 31), j ≠ 29 →
      (path0.after1 (image base) (initial s)).g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    simp [Ne.symm ne]
  refine ⟨by simp, ?_, ?_⟩
  · simp
    exact prev 0 (by decide) (by decide)
  · intro j hj lo hi
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact prev _ _ (by omega)

/-- The registers at the last jump: x0 is the pair, and x19 to x30 are as at the start. -/
theorem restored (w : StateSnap)
    (same : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]) :
    let finish := path1.out (image base) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]
    finish.g[0] = w.g[19] ∧ ∀ j (hj : j < 31), 19 ≤ j → finish.g[j] = s.regs.gpr[j] := by
  intro finish
  have val : finish.g = (((w.g.setIfInBounds 0 w.g[19]).setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 29
      s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    unfold finish path1.out path1.after8 path1.after7 path1.after6
    rw [Transfer.loadX, Transfer.copyX _ _ _ (by decide)]
    rfl
  rw [val]
  refine ⟨by simp, fun j hj lo => ?_⟩
  by_cases a : j = 19
  · subst j; simp
  by_cases b : j = 29
  · subst j; simp
  by_cases c : j = 30
  · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact same j hj (by omega) (by omega)

theorem loc0 (s : State) :
    (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ =
      frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)

theorem stack_at (s : State) (m : header.Held) : (entryOut base s m).sp = frameBase s :=
  (loc0 s).trans (BitVec.add_zero _)

theorem loc2 (s : State) :
    baseOf (path0.after1 (image base) (initial s)).g (path0.after1 (image base) (initial s)).sp 31 +
      BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]

theorem entry_memory (s : State) (m : header.Held) :
    Slots s (entryOut base s m).V ∧ Versions.Effect (memory s) (entryOut base s m).V (frameBase s) 32 := by
  have saved := FrameSlots.storePair (V := (initial s).V)
    ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl)
    ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  have view : (entryOut base s m).V = patch (path0.after1 (image base) (initial s)).V
      (baseOf (path0.after1 (image base) (initial s)).g (path0.after1 (image base) (initial s)).sp 31 +
        BitVec.ofInt 64 16) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData
        64 19 (KitL1.onGpr (path0.after1 (image base) (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  refine ⟨⟨FrameSlots.carry saved.1 (by decide) (by decide) (loc2 s) _,
    FrameSlots.carry saved.2 (by decide) (by decide) (loc2 s) _,
    FrameSlots.storeWord ((Versions.storeReg _ 19 (by decide)).trans (saved19 s)) (loc2 s)⟩, ?_⟩
  refine FrameSlots.effect ?_ (by decide) (by decide) (loc2 s) _
  have v : (path0.after1 (image base) (initial s)).V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1,124,30,31,29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _

theorem Slots.after {out w : StateSnap} {changes : BitVec 64 → Prop}
    (h : Slots s out.V) (after : AfterHeap 4608 out changes w) (sp : out.sp = frameBase s)
    (grant : ByteBudget E s (frameBase s) 32)
    (clear : ∀ q, changes q → ¬ InFootX (frameBase s) 32 q) : Slots s w.V :=
  ⟨after.slot sp grant (by decide) clear (by decide) h.fp,
   after.slot sp grant (by decide) clear (by decide) h.lr,
   after.slot sp grant (by decide) clear (by decide) h.x19⟩

def Clear (own : Own) (s : State) := ∀ q, Library.Stack (32 + 4608) s q → ¬ own.whole q

theorem stack_clear (away : AwayOr own 4640 s (blocks s m) (header.allAreas base s () 4640 m)) :
    Clear own s := fun q hit => away.1 _ List.mem_cons_self q hit

theorem stack_scope (clear : Clear own s) (l : own.Accounted [] (blocks s m))
    (h : History) {p : BitVec 64} {n a : Nat}
    (span : CertiFFI.Card.Interrupt.SpanAt (InFootX (frameBase s) 32) p n a) :
    CertiFFI.Card.Interrupt.SpanAt (touch base s m h) p n a := by
  refine ⟨span.low, span.aligned, ?_⟩
  intro i hi
  have hit := Library.frame_stack (s := s) (F := 32) (room := 4608) (span.covers i hi)
  refine .inl ⟨⟨⟨true, below s 4640, 4640⟩, List.mem_append_left _ List.mem_cons_self, hit⟩, ?_⟩
  rintro ⟨b, mb, x⟩
  obtain ⟨j, le, _, _, whole⟩ := l.given b mb
  exact clear _ hit (whole _ (heap_prefix le x))

abbrev pairBlock : Memory.Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩

theorem read_pair (clear : Clear own s) (l : own.Accounted [] (blocks s m))
    (given : BlockGiven pairBlock E s m.blocks.1) :
    CertiFFI.Card.Interrupt.SpanAt (touch base s m []) (pair s) 8 8 ∧
    ReadOK s (path0.after3 (image base) (initial s)).V (pair s) 8 (text m) := by
  have low : (pair s).toNat + 16 ≤ 2^55 := given.low
  have small : (pair s).toNat + 8 ≤ 2^55 := by omega
  obtain ⟨grant, read, _⟩ := given.read (.inl rfl)
  have view : Versions.wordView (memory s) (pair s + BitVec.ofNat 64 0) 8 (text m) :=
    read.1 0 (by decide)
  rw [BitVec.add_zero] at view
  have mem : (pair s, 16) ∈ header.mine (blocks s m) [] := by
    simpa [Header.mine, Header.news, Header.still, Header.took, filter_all_blocks] using
      (pair_mem (s := s) (m := m))
  refine ⟨⟨small, given.aligned, fun i hi => .inr ⟨_, mem, i, by show i < 16; omega, rfl⟩⟩,
    ⟨?_, fun i hi => grant.normal i (by show i < 16; omega), small⟩⟩
  intro i hi
  obtain ⟨j, le, _, _, whole⟩ := l.given _ pair_mem
  have whole' := whole _ (heap_prefix le (q := pair s + BitVec.ofNat 64 i)
    ⟨i, by show i < 16; omega, rfl⟩)
  exact (Library.outside_frame (room := 4608) (entry_memory s m).2 _
    (fun h => clear _ h whole')).trans (view i hi)

def OutsideFrame (own : Own) (s : State) (V : Bytes) : Prop :=
  ∀ q, KitMem.Untagged q → (memory s q).isSome = true → ¬ own.whole q →
    ¬ Library.Stack (32 + 4608) s q → V q = memory s q

structure SavedFrame (own : Own) (s : State) (w : StateSnap) : Prop where
  sp : w.sp = frameBase s
  saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j]
  slots : Slots s w.V
  far : OutsideFrame own s w.V

theorem saved_entry (own : Own) (s : State) (m : header.Held) :
    SavedFrame own s (entryOut base s m) :=
  ⟨stack_at s m, (entry_regs s m).2.2, (entry_memory s m).1,
    fun q _ _ _ => Library.outside_frame (room := 4608) (entry_memory s m).2 q⟩

theorem arg_of (v : State) (r : Nat) (h : r < 31) : arg 64 v r = v.regs.gpr[r] := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [arg, Claim.reg, h, hi]
/-- After our frame is given back, the 4608 bytes for `free` lie 32 bytes higher, still inside of the lent stack. -/
theorem lower_part (s : State) (j : Nat) : s.regs.SP_EL0 - BitVec.ofNat 64 4608 + BitVec.ofNat 64 j = below s (32 + 4608) + BitVec.ofNat 64 (32 + j) := by
  unfold below
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega
theorem stack_low (q : BitVec 64) (h : ∃ j, j < 4608 ∧ q = s.regs.SP_EL0 - BitVec.ofNat 64 4608 + BitVec.ofNat 64 j) : Library.Stack (32 + 4608) s q := by
  obtain ⟨j, hj, e⟩ := h
  exact ⟨32 + j, by omega, e.trans (lower_part s j)⟩
theorem stack_part (stack : StackGiven (32 + 4608) E s) : ByteBudget E s (s.regs.SP_EL0 - BitVec.ofNat 64 4608) 4608 := by
  exact (stack.less (m := 4608) (by decide) (by decide) (by decide)).bytes

abbrev FreeHolds (base : BitVec 64) (own : Own) (E : Env) (s : State) (m : header.Held) :=
  free.Holds () header.caller base own E s [code base] (calls base s own) (touch base s m) 0

theorem free_call {origin : State} {h : History} {w : StateSnap} {Done : History → State → Prop}
    {pc x : BitVec 64} {offset : Nat}
    (low_ : base.toNat < 2^54) (good : E.Safe) (det : CodeDet E.code) (assume : FreeHolds base own E s m)
    (site : Library.Site plan E [stub base] s pc (stub base) 4608 w)
    (place : offset ∈ free.calls) (atPC : pc = base + BitVec.ofNat 64 offset)
    (clear : Clear own s) (grant : ByteBudget E s (frameBase s) 32)
    (frame : SavedFrame own s w) (tidy : own.Tidy h) (within : own.Within h)
    (arg0 : w.g[0] = x) (due : x = 0 ∨ own.Ours h x)
    (post : ∀ v t r₁ z, arg 64 v 0 = x → own.GoesOn h ⟨0,v,t,r₁⟩ (.system (.takes 0)) →
      SavedFrame own s z → z.g[19] = w.g[19] →
      HeapRest plan E (touch base s m) (calls base s own) own Done s t (⟨0,v,t,r₁⟩ :: h) (pc + 4#64) z) :
    HeapRest plan E (touch base s m) (calls base s own) own Done s origin h pc w := by
  obtain ⟨_, _, ask⟩ := assume (stub_some low_)
  have atEntry (v : State) (e : PathCall.Entry E (stub base) pc origin w v) :
      arg 64 v 0 = x := (e.regs.regs 0 (by decide) (by decide)).trans arg0
  have owes (v : State) (e : PathCall.Entry E (stub base) pc origin w v) :
      own.OwesBlock h v (.system (.takes 0)) := by
    show arg 64 v 0 = 0 ∨ own.Ours h (arg 64 v 0)
    rwa [atEntry v e]
  refine HeapRest.call (k := 0) (distance := 0x4f0) (c := free.contract () header.caller base own h)
    (f := free.far base own s) good det site rfl rfl rfl rfl ?_
    (fun q l => clear q (Library.lent_in frame.sp l)) tidy within ?_ ?_ ?_
  · rw [atPC]
    exact List.mem_map.mpr ⟨offset, place, rfl⟩
  · intro v came owed c changes
    rw [atPC] at came
    let b := ask .call offset place h v came owed c (fun _ => changes)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro v e
    exact ⟨⟨trivial, owes v e⟩, owes v e, fun _ hit => hit.imp_right Or.inl⟩
  · intro v t r₁ z e _ go _ _ after
    have lib : ∀ q, (free.contract () header.caller base own h).Changes v q → own.whole q :=
      fun q hit => hit.elim (within q) (fun b => (owes v e).taken_whole tidy b)
    refine post v t r₁ z (atEntry v e) go ⟨after.sp.trans frame.sp, ?_,
      frame.slots.after after frame.sp grant (fun q change inside =>
        clear q (Library.frame_stack inside) (lib q change)),
      after.far frame.sp lib frame.far⟩ (after.saved 19 (by decide) (by decide) (by decide))
    intro j hj lo hi
    exact (after.saved j hj (by omega) (by omega)).trans (frame.saved j hj lo hi)

theorem works_written (base : BitVec 64) (low_ : base.toNat < 2^54) : WorksJoint header ((), ()) base (fun _ _ => True) (fun _ _ => 4640) none
    (exactly value) handed := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, _, _, given, _⟩, _, lent, _, library, away, init⟩ := prem
  have bg : BlockGiven pairBlock E s m.blocks.1 := given.1
  have nz : pair s ≠ 0 := bg.some
  obtain ⟨heap, only⟩ := init.1 rfl
  have heap : HeapGiven own E (blocks s m) := heap
  have st : own.Starts (blocks s m) := (library rfl).2
  have clear := stack_clear (s := s) (m := m) (own := own) (away rfl)
  have stack : StackGiven (32 + 4608) E s := lent (show (4640 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have apart := noFar (own := own) (s := s) only
  have src := heap.accounted st
  have ask : FreeHolds base own E s m := assume
  have there : ∃ word, E.code (stub base) word :=
    (ask (stub_some low_)).1
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) (loc2 (base := base) s)
  obtain ⟨a4, r4⟩ := read_pair clear src bg
  intro n ours all _ low link
  refine HeapRest.start (own := own) (scope := touch base s m) (fars := calls base s own) start (startSnap s) ?_
  refine HeapRest.path apart (path0.body (img := image base) l good det s _ (initial s) (text m)
    (stack_scope clear src [] a0.1) (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32))
    a0.2 (stack_scope clear src [] a2.1) a2.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s))
    (by rw [pair_addr]; exact a4) (by rw [pair_addr]; exact r4)) ?_
  have site5 := Library.Site.of (library := [stub base]) (target := (stub base)) (i := 5)
    l good (calls_free base _ (by decide +kernel)) there List.mem_cons_self stack (stack_at (base := base) s m)
    (by decide) (by decide) (by decide)
  refine free_call (offset := 0x604) low_ good det ask site5 (by decide) ((pc_at base 5).trans (congrArg (base + ·) (by decide +kernel)))
    clear grant (saved_entry own s m) heap.tidy st.within (entry_regs s m).1 (text_due heap st) ?_
  intro v t r₁ w first go after x19
  have due : own.OwesBlock [] v (.system (.takes 0)) := by
    show arg 64 v 0 = 0 ∨ own.Ours [] (arg 64 v 0)
    rw [first]
    exact text_due heap st
  have firstGo : own.GoesOn [] ⟨0,v,t,r₁⟩ (.system (.takes 0)) := go
  show HeapRest plan E _ _ own _ s t _ (Layout.pc (code base).pc (code base).text 5 + 4#64) w
  rw [pc_next base 5 (by decide +kernel)]
  refine HeapRest.grant grant (fun q b => clear q (Library.frame_stack b)) ?_
  intro grant'
  have sp6 : w.sp = frameBase s + BitVec.ofNat 64 0 := after.sp.trans (BitVec.add_zero _).symm
  have loc7 : baseOf (path1.after6 (image base) w).g (path1.after6 (image base) w).sp 31 + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
    FrameSlots.move sp6 (by decide +kernel)
  have a7 := FrameSlots.grantAt grant' 16 8 8 (by decide) (by decide) (by decide) loc7
  have a8 := FrameSlots.grantAt grant' 0 16 8 (by decide) (by decide) (by decide) sp6
  refine HeapRest.path apart (path1.body (img := image base) l good det t _ w s.regs.gpr[19]
    s.regs.gpr[29] s.regs.gpr[30] (stack_scope clear src [⟨0,v,t,r₁⟩] a7.1)
    (FrameSlots.readWord grant' (by decide) loc7 after.slots.x19)
    (FrameSlots.aligned grant' 0 (by decide) sp6) (stack_scope clear src [⟨0,v,t,r₁⟩] a8.1)
    (FrameSlots.aligned grant' 0 (by decide) sp6)
    (FrameSlots.readPair grant' (by decide) sp6 after.slots.fp after.slots.lr)) ?_
  obtain ⟨r0, regs⟩ := restored (base := base) w after.saved
  have spEnd : (path1.out (image base) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := by
    change w.sp + BitVec.ofInt 64 32 = _
    rw [after.sp]
    exact BitVec.sub_add_cancel _ _
  have x0End : (path1.out (image base) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]).g[0] = pair s := r0.trans (x19.trans (entry_regs (base := base) s m).2.1)
  have tidy := firstGo.tidy heap.tidy
  have within := firstGo.within heap.tidy st.within due
  have lentIn : ∀ q, Library.Lent 4608 (path1.out (image base) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]) q → Library.Stack (32 + 4608) s q := by
    rintro q ⟨j, hj, e⟩
    rw [spEnd] at e
    exact stack_low q ⟨j, hj, e⟩
  obtain ⟨_, _, asked⟩ := ask (stub_some low_)
  have owesLast : ∀ u, First t (path1.out (image base) w s.regs.gpr[19] s.regs.gpr[29] s.regs.gpr[30]) u → arg 64 u 0 = pair s := fun u first => by
    have e : u.regs.gpr[0] = _ := Vector.ext_iff.mp first.regs 0 (by decide)
    exact (arg_of u 0 (by decide)).trans (e.trans x0End)
  show HeapRest plan E _ _ own _ s t _ (Layout.pc (code base).pc (code base).text 9) _
  refine HeapRest.tail (k := 0) (distance := 0x4f0) (target := stub base) (width := (code base).width) (signs := false) (c := free.contract () header.caller base own [⟨0,v,t,r₁⟩]) (f := free.far base own s) good det l there
    (jump_free base 9 (by decide +kernel))
    ((regs 30 (by decide) (by decide)).trans link) spEnd (by rw [spEnd]; exact stack_part stack) (by rw [spEnd]; exact stack.aligned) rfl rfl rfl rfl ?_
    (fun q l => clear q (lentIn q l)) (fun _ => tidy) within ?_ ?_ ?_
  · exact List.mem_map.mpr ⟨0x614, List.mem_singleton_self _, ((pc_at base 9).trans (congrArg (base + ·) (by decide +kernel))).symm⟩
  · intro u came owed c changes
    rw [show Layout.pc (code base).pc (code base).text 9 = base + BitVec.ofNat 64 0x614 from (pc_at base 9).trans (congrArg (base + ·) (by decide +kernel))] at came
    let b := asked .last 0x614 (List.mem_singleton_self _) _ u came owed c (fun _ => changes)
    exact ⟨b.1, fun t r ret => (b.2 t r ret).1⟩
  · intro u first'
    have o : own.OwesBlock [⟨0,v,t,r₁⟩] u (.system (.takes 0)) := by
      show arg 64 u 0 = 0 ∨ own.Ours [⟨0,v,t,r₁⟩] (arg 64 u 0)
      rw [owesLast u first']
      exact .inr (pair_after heap st first firstGo)
    exact ⟨⟨trivial, o⟩, o, fun _ hit => hit.imp_right Or.inl⟩
  intro u d r₂ first' _ _ back pc top floats stays
  have second := owesLast u first'
  let h : History := [⟨0,u,d,r₂⟩, ⟨0,v,t,r₁⟩]
  classical
  let V : Bytes := fun q => if KitMem.Untagged q then memory d q else memory s q
  obtain ⟨news, still, gone⟩ := both_gone (r₁ := r₁) (r₂ := r₂) (t := t) (d := d) first second nz
  have o : own.OwesBlock [⟨0,v,t,r₁⟩] u (.system (.takes 0)) := by
    show arg 64 u 0 = 0 ∨ own.Ours [⟨0,v,t,r₁⟩] (arg 64 u 0)
    rw [second]
    exact .inr (pair_after heap st first firstGo)
  have lib : ∀ q, (free.contract () header.caller base own [⟨0,v,t,r₁⟩]).Changes u q → own.whole q :=
    fun q hit => hit.elim (within q) (fun b => o.taken_whole tidy b)
  have tells : header.Tells (blocks s m) h d V [] ((blocks s m).map Prod.fst) := by
    unfold Header.Tells
    rw [show header.allocates = true by rfl]
    exact ⟨by rw [news]; exact .refl _, by rw [gone], nofun⟩
  refine ⟨nofun, fun _ => follows_none rfl .., _, rfl, fun _ => ⟨pc, floats⟩, d.regs.gpr, V, Eq.mp (congrArg (header.Tells (blocks s m) h d V []) (gone_same (header.seen s) m)) tells,
    ?_, ?_, by simp [AllPoint], trivial, nofun, trivial, trivial, ?_, ?_⟩
  · rw [show hs = blocks s m from rfl, still]
    exact ⟨stays, rfl, top, trivial, fun q lo => (ite_eq_left lo).symm⟩
  · intro j hj ge n30 n18
    have ge : 18 ≤ j := ge
    have n18 : j ≠ 18 := n18 rfl
    exact (back.saved j hj (by omega) n30).trans (regs j hj (by omega))
  · rw [show hs = blocks s m from rfl, still]
    intro q has outside no
    by_cases lo : KitMem.Untagged q
    · rw [show V q = memory d q from ite_eq_left lo]
      have notWhole : ¬ own.whole q := fun whole => by obtain ⟨_, mb, _⟩ := no rfl whole; cases mb
      have notStack : ¬ Library.Stack (32 + 4608) s q := fun stk => outside _ (List.mem_append_left _ List.mem_cons_self) rfl stk
      have old : w.V q = memory s q := after.far q lo has notWhole notStack
      exact (back.same q lo (by show (w.V q).isSome = true; rwa [old]) (fun c => notWhole (lib q c)) (fun l => notStack (lentIn q l))).trans old
    · exact ite_eq_right lo
  · rw [show hs = blocks s m from rfl, gone]
    exact ⟨V, fun _ _ => rfl, ⟨.inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩

theorem works (base : BitVec 64) (low_ : base.toNat < 2^54) : WorksJoint header ((), ()) base (fun _ _ => True) (fun _ _ => 4640) none (exactly value) (handedAt header places) := by
  refine ⟨(works_written base low_).1, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have nz : (header.seen s).x 0 ≠ 0#64 := prem.2.2.2.1.2.2.2.2.2.1.1.some
  have e : hs = header.handed (handed (header.seen s) m) := congrArg header.handed (handed_same nz)
  have w := (works_written base low_).2 plan E s l good det start own hid m
  rw [← e] at w
  exact w prem

end CertiFFI.Card.Tests.DropPairJump
end
