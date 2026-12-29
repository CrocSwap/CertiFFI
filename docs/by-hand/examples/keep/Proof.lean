/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointVectorJump
import OpenDoor.keep
import OpenDoor.keep.Paths
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.AccessWindow
/-! `double x = *from; f(); *to = x;` with a function f that nobody knows, called through a pointer. gcc keeps x in d8 over the call, so the proof needs two things: that f keeps d8, which the calling convention promises,
and that our function gives d8 back to its own caller. The value is copied bit for bit; also a NaN stays as it is. -/
noncomputable section
namespace OpenDoor.keep
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Interrupt (SpanAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
section
abbrev parts : List Part := [⟨0,8,1,[]⟩]
abbrev cell (r : Nat) (u : Use) : Block := ⟨.reg r,8,1,parts,u,false,true⟩
/-- What is ASSUMED about the function behind x2, for the call at 0x5b8: it keeps the calling convention, needs at most 512 bytes of stack, may write any word to `*from`, changes no other byte that we know, and returns nothing.
It may be another function in each call. -/
abbrev desc : Described := { blocks := [cell 0 .update], answer := .void, allowed := fun _ _ => True }
abbrev callback : Assumption := { entry := .behind (.reg 2), room := 512, calls := [0x5b8], says := .described desc }
/-- x0 = `from` (read; the called function may change it), x1 = `to` (written), x2 the function. d8 to d15 are kept, as the calling convention asks (`vectors`). -/
abbrev header : Header :=
  { code := code, blocks := [cell 0 .update, cell 1 .fill], assumed := [callback],
    free18 := true, kept := 18, vectors := .float [] none, answer := .void }
def anyWord : desc.Model := fun _ _ out => out.fresh = []
abbrev models : Models header.assumed := (anyWord, ())
def allowed (a : header.Seen) (_ : header.Held) := a.x 2 ≠ 0
/-- At the end `*to` is the word that stood at `from` at the START. About `*from` nothing is said. -/
def value (_ : header.Seen) (m : header.Held) (e : End header) : Prop :=
  ∃ y : Contents parts, e = .returns ⟨(), (), ⟨(y,m.blocks.1,()),(),(),(),(),()⟩, []⟩
theorem sound : header.sound 544 = true := by decide +kernel
abbrev cells (s : State) : List Area :=
  [⟨true, below s 544, 544⟩, ⟨true, s.regs.gpr[0], 8⟩, ⟨true, s.regs.gpr[1], 8⟩]

variable {E : Env} {s v : State} {V U : Bytes} {p q : BitVec 64}
  {n m : Nat} {a b : Area}

theorem disjoint (sep : Versions.Apart p n q m) {x : BitVec 64} (first : Claim.bytes p n x)
    (second : Claim.bytes q m x) : False := by
  obtain ⟨i, hi, e⟩ := first
  obtain ⟨j, hj, f⟩ := second
  have h := sep j hj
  rw [← f, e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at h
  omega

theorem offset_far {x : BitVec 64} (no : ¬ Claim.bytes p n x) : n ≤ (x - p).toNat := by
  refine Nat.le_of_not_lt fun h => no ⟨_, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem apartAt {as_ : List Area} (sep : ApartAll [] as_) (i j : Nat)
    (hi : i < as_.length) (hj : j < as_.length) (lt : i < j) (w : as_[i].written = true) :
    Versions.Apart as_[i].start as_[i].size as_[j].start as_[j].size := by
  rcases sep i j hi hj lt with h | h | h | h
  · exact absurd (w.symm.trans h.1) (by decide)
  · exact h
  · cases h.1
  · cases h

theorem single {z : Contents parts} :
    Holds V p parts z ↔ Versions.wordView V p 8 z.1[0] := by
  constructor
  · intro h
    have h0 := h.1 0 (by decide)
    change Versions.wordView V (p + 0#64) 8 z.1[0] at h0
    rwa [BitVec.add_zero] at h0
  · intro h
    refine ⟨?_, trivial⟩
    intro i hi
    have : i < 1 := hi
    obtain rfl : i = 0 := by omega
    change Versions.wordView V (p + 0#64) 8 z.1[0]
    rwa [BitVec.add_zero]

theorem written {z : Contents parts} {r : Nat} {u : Use} (h : Versions.wordView V (arg 64 s r) 8 z.1[0]) :
    WrittenBlock s (cell r u) V z :=
  ⟨single.mpr h, ⟨fun _ _ => .inl rfl, trivial⟩, nofun⟩

abbrev d8 (g : IsaWitness.Std.Simd.Bank) : BitVec 64 := (g 8).extractLsb' 0 64
abbrev put8 (g : IsaWitness.Std.Simd.Bank) (x : BitVec 64) := IsaWitness.Std.Simd.put g 8 (x.zeroExtend 128)

theorem low8 (x : BitVec 64) : (x.zeroExtend 128).extractLsb' 0 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.zeroExtend, hi, show i < 128 by omega]

theorem held8 {g w : IsaWitness.Std.Simd.Bank} {x : BitVec 64} (h : Simd.Frame (put8 g x) w) :
    d8 w = x :=
  (show d8 w = (x.zeroExtend 128).extractLsb' 0 64 from h 8 (by decide) (by decide)).trans (low8 x)

theorem restored {g w : IsaWitness.Std.Simd.Bank} {x : BitVec 64} (h : Simd.Frame (put8 g x) w) :
    Simd.Frame g (put8 w (d8 g)) := by
  intro i lo hi
  by_cases eq : i = (8 : BitVec 5).toFin
  · subst i
    exact low8 (d8 g)
  · have e := h i lo hi
    simp only [put8, IsaWitness.Std.Simd.put, ite_eq_right eq] at e ⊢
    exact e

abbrev contract (base : BitVec 64) (own : Own) := callback.contract anyWord header.caller base own []
variable {base : BitVec 64} {own : Own} {z : Contents parts}

theorem finds (src : BlockGiven (cell 0 .update) E s z) (walk : Walks (seeReset s) (seeReset v))
    (reg0 : v.regs.gpr[0] = s.regs.gpr[0])
    (same : Versions.SameOn (memory s) (memory v) s.regs.gpr[0] 8) :
    desc.Finds base own [] E v ⟨(z,()),(),(),(),(),(),()⟩ := by
  refine ⟨⟨?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  have g := src.write (by decide)
  have eq : (cell 0 .update).base v = (cell 0 .update).base s := reg0
  refine ⟨by rw [eq]; exact src.some, by rw [eq]; exact src.low, by rw [eq]; exact src.aligned, ?_, ?_⟩
  · intro _
    rw [eq]
    obtain ⟨rd, view, valid⟩ := src.read (.inr rfl)
    refine ⟨⟨⟨rd.low, fun j hj => walk.normal (rd.normal j hj)⟩, ?_⟩, single.mpr ((single.mp view).carry same), valid⟩
    intro j hj
    exact (congrArg Option.isSome (same j hj)).trans (rd.present j hj)
  · intro _
    rw [eq]
    exact ⟨⟨g.low, fun j hj => walk.normal (g.normal j hj)⟩, fun j hj => (g.byte j hj).carry walk, g.inW⟩

theorem owes (src : BlockGiven (cell 0 .update) E s z) (walk : Walks (seeReset s) (seeReset v))
    (reg0 : v.regs.gpr[0] = s.regs.gpr[0])
    (same : Versions.SameOn (memory s) (memory v) s.regs.gpr[0] 8)
    (height : v.regs.SP_EL0 = below s 32) (sep : Versions.Apart (below s 544) 544 s.regs.gpr[0] 8) :
    (contract base own).Owes 512 E v := by
  refine ⟨⟨nofun, nofun, _, finds src walk reg0 same, ?_, nofun⟩, trivial⟩
  intro i j hi hj lt
  have : j < 2 := hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  refine .inr (.inl ?_)
  change Versions.Apart (below v 512) 512 v.regs.gpr[0] 8
  have eq : below v 512 = below s 544 := by
    unfold below at *
    rw [height, BitVec.sub_sub, ← BitVec.ofNat_add]
  rw [eq, reg0]
  exact fun i hi => Nat.le_trans (by decide : 512 ≤ 544) (sep i hi)

theorem changed (reg0 : v.regs.gpr[0] = s.regs.gpr[0]) (h : (contract base own).Changes v q) :
    Claim.bytes s.regs.gpr[0] 8 q := by
  rcases h with ((h | ⟨_, _, _, a, mem, _, ha⟩) | h)
  · cases h.1
  · obtain rfl := List.mem_singleton.mp mem
    rw [← reg0]
    exact ha
  · cases h

theorem afterSource {t : State} (src : BlockGiven (cell 0 .update) E s z)
    (walk : Walks (seeReset s) (seeReset v)) (reg0 : v.regs.gpr[0] = s.regs.gpr[0])
    (same : Versions.SameOn (memory s) (memory v) s.regs.gpr[0] 8)
    (back : (contract base own).Gives v t) (plain : ∀ q, Untagged q → V q = memory t q)
    (eff : Versions.Effect V U s.regs.gpr[1] 8)
    (apart : Versions.Apart s.regs.gpr[0] 8 s.regs.gpr[1] 8) :
    ∃ y : Contents parts, WrittenBlock s (cell 0 .update) U y := by
  obtain ⟨out, _, _, _, left⟩ := back.1.2 E _ (finds src walk reg0 same)
  have hb : WrittenBlock v (cell 0 .update) (memory t) out.left.blocks.1 := left.1.1
  have hw : Versions.wordView (memory t) v.regs.gpr[0] 8 out.left.blocks.1.1[0] := single.mp hb.1
  rw [reg0] at hw
  refine ⟨out.left.blocks.1, written ?_⟩
  intro i hi
  exact (eff _ (offset_far fun hit => disjoint apart ⟨i,hi,rfl⟩ hit)).trans
    ((plain _ (Library.untagged_at (p := s.regs.gpr[0]) (n := 8) src.low hi)).trans (hw i hi))

theorem roomFacts (stack : StackGiven 544 E s) :
    ByteBudget E s (below s 32 - 512#64) 512 ∧ (below s 32).toNat < s.regs.SP_EL0.toNat ∧
    (below s 32).toNat % 16 = 0 := by
  have fits := stack.room
  have low := stack.low
  have aligned := stack.aligned
  refine ⟨?_, ?_, ?_⟩
  · have g := stack.bytes.slice 0 512 (by decide)
    have e : below s 544 + BitVec.ofNat 64 (16 * 0) = below s 32 - 512#64 := by
      unfold below
      rw [BitVec.add_zero, BitVec.sub_sub]
      rfl
    rwa [e] at g
  all_goals simp only [below, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem expandFrame {a : Nat} (h : SpanAt (InFootX (below s 32) 32) p n a) :
    SpanAt (InAreas (cells s)) p n a :=
  ⟨h.low, h.aligned, fun i hi => ⟨_, List.mem_cons_self .., Library.frame_stack (F := 32) (room := 512) (h.covers i hi)⟩⟩

theorem slotAfter {k : Nat} {x : BitVec 64} (apart : Versions.Apart (below s 544) 544 p 8)
    (eff : Versions.Effect V U p 8) (fit : k + 8 ≤ 32)
    (slot : Saved.Spill V (below s 32 + BitVec.ofNat 64 k) 8 x) :
    Saved.Spill U (below s 32 + BitVec.ofNat 64 k) 8 x := by
  apply slot.carry
  intro i hi
  apply eff
  apply offset_far
  exact disjoint apart (Library.frame_stack (F := 32) (room := 512)
    ⟨k + i, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl⟩)
end

open Steps.keep
open IsaWitness.Std.Simd (bank)
variable {plan : AccessPlan} {E : Env} {s : State} {base : BitVec 64}

def before (img : Image) (s : State) : Simd.Snap :=
  ⟨path0.out img (initial s), bank s⟩
def stored (img : Image) (s : State) : Simd.Snap :=
  Simd.withStore (before img s) .double 8 (Simd.address (before img s) 31 + BitVec.ofInt 64 24)
def atCall (img : Image) (s : State) := path1.out img (stored img s).core

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (below s 32 + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (below s 32 + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  reg : Saved.Spill V (below s 32 + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  vec : Saved.Spill V (below s 32 + BitVec.ofNat 64 24) 8 (d8 (bank s))

variable {img : Image}

theorem height (img : Image) (s : State) : (before img s).core.sp = below s 32 := by
  change s.regs.SP_EL0 + LoadStore.StpPre.offset ⟨1,124,30,31,29⟩ = _
  rw [below, BitVec.sub_eq_add_neg]
  rfl

theorem oldReg (img : Image) (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) :
    (stored img s).core.g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  exact Vector.getElem_setIfInBounds_ne _ (by omega)

theorem move19 (img : Image) (t : StateSnap) :
    (path1.out img t).g = t.g.setIfInBounds 19 t.g[1] :=
  congrArg (fun x => t.g.setIfInBounds 19 x) (Transfer.copyX t.g 1 19 (by decide))

theorem callReg (img : Image) (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) (n : j ≠ 19) :
    (atCall img s).g[j] = s.regs.gpr[j] := by
  rw [atCall, move19, Vector.getElem_setIfInBounds_ne _ (by omega)]
  exact oldReg img s j hj ne

theorem copied (img : Image) (s : State) : (atCall img s).g[19] = s.regs.gpr[1] := by
  rw [atCall, move19, Vector.getElem_setIfInBounds_self]
  exact oldReg img s 1 (by decide) (by decide)

theorem enter (l : Steps.keep.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (grant : ByteBudget E s (below s 32) 32)
    {z : Contents parts} (src : BlockGiven (cell 0 .update) E s z)
    (sep : Versions.Apart (below s 544) 544 s.regs.gpr[0] 8)
    {fars : List Far} {Done : History → State → Prop}
    (rest : Slots s (atCall img s).V → Versions.Effect (memory s) (atCall img s).V (below s 32) 32 →
      RestFp plan E (InAreas (cells s)) fars Done s [] (site img 6) ⟨atCall img s, put8 (bank s) z.1[0]⟩) :
    RestFp plan E (InAreas (cells s)) fars Done s [] (site img 0) ⟨initial s,bank s⟩ := by
  have top := FrameSlots.top s.regs.SP_EL0 32
  have loc : (initial s).sp + LoadStore.StpPre.offset ⟨1,124,30,31,29⟩ = below s 32 + BitVec.ofNat 64 0 :=
    (height img s).trans (BitVec.add_zero _).symm
  have a := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc
  refine RestFp.scalar l keeps (fun _ L => path0.body (img := img) L good det s _ (initial s)
    (expandFrame a.1) (FrameSlots.aligned grant 2 (by decide) top) a.2) ?_
  have pos : Simd.address (before img s) 31 + BitVec.ofInt 64 24 = below s 32 + BitVec.ofNat 64 24 :=
    congrArg (· + 24#64) (height img s)
  have b := FrameSlots.grantAt grant 24 8 1 (by decide) (by decide) (by decide) pos
  have align := FrameSlots.aligned grant 0 (by decide) loc
  refine RestFp.own (SimdRecord.withFp (vector2.step (img := img) l good det s _ (before img s) align (expandFrame b.1) b.2)) ?_
  have pair := FrameSlots.storePair (V := memory s) (Versions.storeReg s.regs.gpr 29 (by decide)) (Versions.storeReg s.regs.gpr 30 (by decide)) loc
  let f0 := fun j => (IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (IsaWitness.Release.Export.KitL1.onGpr s.regs.gpr)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (IsaWitness.Release.Export.KitL1.onGpr s.regs.gpr))).extractLsb' (8 * j) 8
  let f2 := fun j => (d8 (bank s)).extractLsb' (8 * j) 8
  let f4 := fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (IsaWitness.Release.Export.KitL1.onGpr (stored img s).core.g))).extractLsb' (8 * j) 8
  have mem0 : Versions.Effect (memory s) (before img s).core.V (below s 32) 32 := by
    exact FrameSlots.effect (n := 32) (size := 16) (V := memory s) (U := memory s) (fun _ _ => rfl) (by decide) (by decide) loc f0
  have mem2 : Versions.Effect (memory s) (stored img s).core.V (below s 32) 32 :=
    FrameSlots.effect (size := 8) mem0 (by decide) (by decide) pos f2
  have far := Library.outside_frame (s := s) (F := 32) (room := 512) mem2
  have at0 : Simd.address (stored img s) 0 + BitVec.ofInt 64 0 = s.regs.gpr[0] := by
    change (stored img s).core.g[0] + 0#64 = _
    rw [BitVec.add_zero, oldReg _ _ _ _ (by decide)]
  obtain ⟨rd, read, _⟩ := src.read (.inr rfl)
  have read0 : ReadOK s (stored img s).core.V s.regs.gpr[0] 8 z.1[0] := by
    apply rd.readOK
    intro i hi
    exact (far _ (fun hit => disjoint sep hit ⟨i,hi,rfl⟩)).trans (single.mp read i hi)
  have span : SpanAt (InAreas (cells s)) s.regs.gpr[0] 8 1 :=
    ⟨src.low, src.aligned, fun i hi => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), i,hi,rfl⟩⟩
  refine RestFp.own (SimdRecord.withFp (vector3.step (img := img) l good det s _ (stored img s) z.1[0] (at0 ▸ span) (at0 ▸ read0))) ?_
  have pos4 : baseOf (stored img s).core.g (stored img s).core.sp 31 + BitVec.ofInt 64 16 = below s 32 + BitVec.ofNat 64 16 :=
    congrArg (· + 16#64) (height img s)
  have c := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) pos4
  refine RestFp.scalar l keeps (fun _ L => path1.body (img := img) L good det s _ (stored img s).core (expandFrame c.1) c.2 align) ?_
  have vec : Saved.Spill (stored img s).core.V (below s 32 + BitVec.ofNat 64 24) 8 (d8 (bank s)) := by
    rw [← pos]
    exact Saved.Spill.store (before img s).core.V _ 8 _ (by decide)
  have reg := FrameSlots.storeWord (V := (stored img s).core.V)
    ((Versions.storeReg (stored img s).core.g 19 (by decide)).trans (oldReg img s 19 (by decide) (by decide))) pos4
  have carry {k : Nat} {x : BitVec 64} (fit : k + 8 ≤ 16) (small : k + 8 ≤ 2^55)
      (slot : Saved.Spill (before img s).core.V (below s 32 + BitVec.ofNat 64 k) 8 x) :
      Saved.Spill (atCall img s).V (below s 32 + BitVec.ofNat 64 k) 8 x := by
    have t : Saved.Spill (stored img s).core.V (below s 32 + BitVec.ofNat 64 k) 8 x :=
      FrameSlots.carry (size := 8) slot (.inl (by omega)) ⟨small,by decide⟩ pos f2
    exact FrameSlots.carry (size := 8) t (.inl fit) ⟨small,by decide⟩ pos4 f4
  exact rest ⟨carry (by decide) (by decide) pair.1, carry (by decide) (by decide) pair.2, reg,
    FrameSlots.carry (size := 8) vec (by decide) (by decide) pos4 f4⟩
    (FrameSlots.effect (size := 8) mem2 (by decide) (by decide) pos4 f4)

def wrote (w : StateSnap) (g : IsaWitness.Std.Simd.Bank) : Simd.Snap :=
  Simd.withStore ⟨w,g⟩ .double 8 (Simd.address ⟨w,g⟩ 19 + BitVec.ofInt 64 0)

theorem saved19 (img : Image) (w : StateSnap) (z : BitVec 64) :
    (path2.out img w z).g = w.g.setIfInBounds 19 z :=
  congrArg (fun x => w.g.setIfInBounds 19 x) (Transfer.loadX z)

theorem leaveFrame (l : Steps.keep.Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (grant : ByteBudget E s (below s 32) 32) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    {z : Contents parts} (dst : BlockGiven (cell 1 .fill) E s z)
    (sep : Versions.Apart (below s 544) 544 s.regs.gpr[1] 8)
    {w : StateSnap} {g : IsaWitness.Std.Simd.Bank} {x : BitVec 64}
    (sp : w.sp = below s 32) (addr : w.g[19] = s.regs.gpr[1])
    (saved : ∀ j (hj : j < 31), 20 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j])
    (slots : Slots s w.V) (frame : Simd.Frame (put8 (bank s) x) g)
    {fars : List Far} {Done : History → State → Prop} {h : History}
    (post : ∀ t V, Simd.Enabled t → t.regs.FPCR = 0#64 → t.regs._PC = E.ret → Library.LowFloats s t →
      atState s t.regs.gpr s.regs.SP_EL0 none V t → (∀ j (hj : j < 31), 19 ≤ j → t.regs.gpr[j] = s.regs.gpr[j]) →
      Versions.Effect w.V V s.regs.gpr[1] 8 → Versions.wordView V s.regs.gpr[1] 8 x → Done h t) :
    RestFp plan E (InAreas (cells s)) fars Done s h (site img 7) ⟨w,g⟩ := by
  have p : Simd.address ⟨w,g⟩ 19 + BitVec.ofInt 64 0 = s.regs.gpr[1] :=
    (BitVec.add_zero w.g[19]).trans addr
  have span : SpanAt (InAreas (cells s)) s.regs.gpr[1] 8 1 :=
    ⟨dst.low,dst.aligned,fun i hi => ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), i,hi,rfl⟩⟩
  have wr : WriteNormalOK E s s.regs.gpr[1] 8 := (dst.write (by decide)).writeNormalOK
  refine RestFp.own (SimdRecord.withFp (vector7.step (img := img) l good det s _ ⟨w,g⟩ (p ▸ span) (p ▸ wr))) ?_
  let a := (wrote w g).core
  have view : a.V = Simd.storeBytes w.V s.regs.gpr[1] 8 x := by
    change Simd.storeBytes w.V (Simd.address ⟨w,g⟩ 19 + BitVec.ofInt 64 0) 8 (d8 g) = _
    rw [p, held8 frame]
  have eff : Versions.Effect w.V a.V s.regs.gpr[1] 8 := by
    rw [view]
    exact Versions.Effect.ofPatch _ _ _ _
  have loc : a.sp = below s 32 + BitVec.ofNat 64 0 := sp.trans (BitVec.add_zero _).symm
  have pos : baseOf a.g a.sp 31 + BitVec.ofInt 64 16 = below s 32 + BitVec.ofNat 64 16 :=
    congrArg (· + 16#64) sp
  have acc := FrameSlots.grantAt grant 16 8 8 (by decide) (by decide) (by decide) pos
  have align := FrameSlots.aligned grant 0 (by decide) loc
  refine RestFp.scalar l keeps (fun _ L => path2.body (img := img) L good det s _ a s.regs.gpr[19]
    (expandFrame acc.1) (FrameSlots.readWord grant (by decide) pos (slotAfter sep eff (by decide) slots.reg)) align) ?_
  let b := path2.out img a s.regs.gpr[19]
  have pos9 : Simd.address ⟨b,g⟩ 31 + BitVec.ofInt 64 24 = below s 32 + BitVec.ofNat 64 24 :=
    congrArg (· + 24#64) sp
  have acc9 := FrameSlots.grantAt grant 24 8 1 (by decide) (by decide) (by decide) pos9
  refine RestFp.own (SimdRecord.withFp (vector9.step (img := img) l good det s _ ⟨b,g⟩ (d8 (bank s)) align (expandFrame acc9.1)
    (FrameSlots.readWord grant (by decide) pos9 (slotAfter sep eff (by decide) slots.vec)))) ?_
  have acc10 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) loc
  refine RestFp.scalar l keeps (fun _ L => path3.body (img := img) L good det s _ b s.regs.gpr[29] s.regs.gpr[30]
    (expandFrame acc10.1) align (FrameSlots.readPair grant (by decide) loc (slotAfter sep eff (by decide) slots.fp)
      (slotAfter sep eff (by decide) slots.lr))) ?_
  let c := path3.out img b s.regs.gpr[29] s.regs.gpr[30]
  have regs : ∀ j (hj : j < 31), 19 ≤ j → c.g[j] = s.regs.gpr[j] := by
    intro j hj ge
    change ((b.g.setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30])[j] = _
    have e : b.g = w.g.setIfInBounds 19 s.regs.gpr[19] := saved19 _ _ _
    rw [e]
    by_cases h30 : j = 30
    · subst j; simp
    by_cases h29 : j = 29
    · subst j; simp
    by_cases h19 : j = 19
    · subst j; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact saved _ hj (by omega) (by omega)
  have top : c.sp = s.regs.SP_EL0 := (congrArg (· + 32#64) sp).trans (BitVec.sub_add_cancel _ _)
  refine RestFp.finish (i := 11) l good det (by decide +kernel) low ((regs 30 (by decide) (by decide)).trans link)
    (restored frame) ?_
  intro t stop floats full
  have snap : atSnap s c t := full.1.1
  refine post t a.V full.1.2.2 full.2 stop floats ⟨snap.1, rfl, snap.2.2.1.trans top, trivial, snap.2.2.2.2⟩ ?_ eff ?_
  · rw [snap.2.1]; exact regs
  · rw [view]
    exact Saved.Spill.store _ _ _ _ (by decide)

theorem across {out : StateSnap} (l : Steps.keep.Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (own : Own) (m : header.Held)
    (src : BlockGiven (cell 0 .update) E s m.blocks.1) (dst : BlockGiven (cell 1 .fill) E s m.blocks.2.1)
    (left : Versions.Apart (below s 544) 544 s.regs.gpr[0] 8)
    (right : Versions.Apart (below s 544) 544 s.regs.gpr[1] 8)
    (both : Versions.Apart s.regs.gpr[0] 8 s.regs.gpr[1] 8)
    (stack : StackGiven (32 + 512) E s)
    (there : ∃ w, E.code s.regs.gpr[2] w)
    (assume : ∀ v, Comes .quiet [callback.far base own s] own E s (.behind (.reg 2)) .call
      (base + BitVec.ofNat 64 0x5b8) s.regs.gpr[2] [] v → Owed E s (.behind (.reg 2)) .call s.regs.gpr[2] 512 v →
      (contract base own).Owes 512 E v → Behaves .quiet false .call (contract base own) E 512 v own [])
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (slots : Slots s out.V) (effect : Versions.Effect (memory s) out.V (below s 32) 32)
    (sp : out.sp = below s 32) (copy : out.g[19] = s.regs.gpr[1])
    (regs : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 19 → out.g[j] = s.regs.gpr[j]) :
    RestFp plan E (InAreas (cells s)) [callback.far base own s]
      (fun h t => Simd.Enabled t ∧ (true = true → header.Follows base own E value s m h) ∧
        ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives base E s t e) ∧
          header.Holds base s own m 544 (cells s) [] h t e)
      s [] (site (image base) 6) ⟨out,put8 (bank s) m.blocks.1.1[0]⟩ := by
  let img := image base
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  obtain ⟨budget, belowTop, level⟩ := roomFacts stack
  have at6 : site img 6 = base + BitVec.ofNat 64 0x5b8 := by
    change base + 0x5a0#64 + 0#64 + 24#64 = _
    rw [BitVec.add_zero, BitVec.add_assoc]; rfl
  have at7 : site img 6 + 4#64 = site img 7 := by
    unfold site Layout.pc
    rw [BitVec.add_assoc]; rfl
  have row : BlrSite E [callback.far base own s] s 0 (.reg 2) (site img 6) s.regs.gpr[2] 2 512 out := by
    refine ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr at6⟩, there, l.code 6 (by decide),
      by decide, regs 2 (by decide) (by decide) (by decide), List.mem_singleton.mpr rfl,
      by rw [at7]; exact ⟨_, l.code 7 (by decide)⟩, sp ▸ budget, sp ▸ belowTop, sp ▸ level⟩
  have reg0 : ∀ v, Through.Came E s.regs.gpr[2] (site img 6) s out v → v.regs.gpr[0] = s.regs.gpr[0] :=
    fun _ e => (e.reg 0 (by decide) (by decide)).trans (regs 0 (by decide) (by decide) (by decide))
  have same : ∀ v, Through.Came E s.regs.gpr[2] (site img 6) s out v →
      Versions.SameOn (memory s) (memory v) s.regs.gpr[0] 8 := by
    intro v e i hi
    exact (e.mem _ (Library.untagged_at (p := s.regs.gpr[0]) (n := 8) src.low hi)).trans
      (Library.outside_frame (s := s) (F := 32) (room := 512) effect _ (fun hit => disjoint left hit ⟨i,hi,rfl⟩))
  refine RestFp.blr (c := contract base own) (own := own) (signs := false) good det
    (fun v came due owe => assume v (at6 ▸ came) due owe)
    row (by decide +kernel) (fun v e _ _ => owes src e.walk (reg0 v e) (same v e) (e.sp.trans sp) left)
    (fun _ _ gives on zero => ⟨gives.2.2.1 on, gives.2.2.2 zero⟩) ?_
  intro v d w e _ back _ plain behind frame
  have clear : ∀ q, (contract base own).Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 32 s q :=
    fun _ ch hit => disjoint left (Library.frame_stack (room := 512) hit) (changed (reg0 v e) ch)
  have small := Library.StackGiven.small stack
  have now : Slots s w.V := ⟨behind.slot sp small clear (by decide) slots.fp, behind.slot sp small clear (by decide) slots.lr,
    behind.slot sp small clear (by decide) slots.reg, behind.slot sp small clear (by decide) slots.vec⟩
  rw [at7]
  refine leaveFrame l good det grant low link dst right (behind.sp.trans sp)
    ((behind.saved 19 (by decide) (by decide) (by decide)).trans (copy))
    (fun j hj ge lt => (behind.saved j hj (by omega) (by omega)).trans (regs j hj (by omega) (by omega))) now frame ?_
  intro t V on zero stop floats snap saved eff word
  obtain ⟨y, source⟩ := afterSource src e.walk (reg0 v e) (same v e) back plain eff both
  refine ⟨on, fun _ => trivial, _, ⟨y, rfl⟩, fun _ => ⟨stop, floats⟩, _, _, rfl, snap, ?_,
    by simp [AllPoint], trivial, nofun, zero, trivial, ?_, ⟨source, written word, trivial⟩,
    trivial, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne
    exact saved j hj (by have : 18 ≤ j := ge; omega)
  · intro q outside
    have stackFar : ¬ Library.Stack 544 s q := outside _ (List.mem_cons_self ..) rfl
    have fromFar : ¬ Claim.bytes s.regs.gpr[0] 8 q := outside _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl
    have toFar : ¬ Claim.bytes s.regs.gpr[1] 8 q := outside _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) rfl
    exact (eff q (offset_far toFar)).trans ((behind.same q (fun h => fromFar (changed (reg0 v e) h))
      (fun hit => stackFar (Library.lent_in sp hit))).trans (Library.outside_frame (s := s) (F := 32) (room := 512) effect q stackFar))

/-- The call is really made. If it were not, the assumption would hold for a function that promises `False`, too, and then the end would be false. -/
theorem reached {out : StateSnap} (l : Steps.keep.Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (own : Own) (m : header.Held)
    (src : BlockGiven (cell 0 .update) E s m.blocks.1)
    (left : Versions.Apart (below s 544) 544 s.regs.gpr[0] 8)
    (stack : StackGiven (32 + 512) E s)
    (there : ∃ w, E.code s.regs.gpr[2] w)
    (effect : Versions.Effect (memory s) out.V (below s 32) 32)
    (sp : out.sp = below s 32)
    (regs : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 19 → out.g[j] = s.regs.gpr[j]) :
    (∃ v, Comes .quiet [callback.far base own s] own E s (.behind (.reg 2)) .call (base + BitVec.ofNat 64 0x5b8) s.regs.gpr[2] [] v ∧
        Owed E s (.behind (.reg 2)) .call s.regs.gpr[2] 512 v ∧ (contract base own).Owes 512 E v) ∨
    RestFp plan E (InAreas (cells s)) [callback.far base own s] (fun _ _ => False) s [] (site (image base) 6) ⟨out,put8 (bank s) m.blocks.1.1[0]⟩ := by
  let img := image base
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  obtain ⟨budget, belowTop, level⟩ := roomFacts stack
  have at6 : site img 6 = base + BitVec.ofNat 64 0x5b8 := by
    change base + 0x5a0#64 + 0#64 + 24#64 = _
    rw [BitVec.add_zero, BitVec.add_assoc]; rfl
  have at7 : site img 6 + 4#64 = site img 7 := by
    unfold site Layout.pc
    rw [BitVec.add_assoc]; rfl
  have row : BlrSite E [callback.far base own s] s 0 (.reg 2) (site img 6) s.regs.gpr[2] 2 512 out := by
    refine ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr at6⟩, there, l.code 6 (by decide),
      by decide, regs 2 (by decide) (by decide) (by decide), List.mem_singleton.mpr rfl,
      by rw [at7]; exact ⟨_, l.code 7 (by decide)⟩, sp ▸ budget, sp ▸ belowTop, sp ▸ level⟩
  have reg0 : ∀ v, Through.Came E s.regs.gpr[2] (site img 6) s out v → v.regs.gpr[0] = s.regs.gpr[0] :=
    fun _ e => (e.reg 0 (by decide) (by decide)).trans (regs 0 (by decide) (by decide) (by decide))
  have same : ∀ v, Through.Came E s.regs.gpr[2] (site img 6) s out v →
      Versions.SameOn (memory s) (memory v) s.regs.gpr[0] 8 := by
    intro v e i hi
    exact (e.mem _ (Library.untagged_at (p := s.regs.gpr[0]) (n := 8) src.low hi)).trans
      (Library.outside_frame (s := s) (F := 32) (room := 512) effect _ (fun hit => disjoint left hit ⟨i,hi,rfl⟩))
  by_cases no : ∃ v, Comes .quiet [callback.far base own s] own E s (.behind (.reg 2)) .call (base + BitVec.ofNat 64 0x5b8) s.regs.gpr[2] [] v ∧
      Owed E s (.behind (.reg 2)) .call s.regs.gpr[2] 512 v ∧ (contract base own).Owes 512 E v
  · exact .inl no
  · exact .inr (RestFp.blr (c := { contract base own with Gives := fun _ _ => False }) (own := own) (signs := false) good det
      (fun v came due owe => absurd ⟨v, at6 ▸ came, due, owe⟩ no) row (by decide +kernel)
      (fun v e _ _ => owes src e.walk (reg0 v e) (same v e) (e.sp.trans sp) left) (fun _ _ no _ _ => no.elim) (fun _ _ _ _ _ no => no.elim))

/-- For every load address and every function behind x2 as described. -/
theorem works (base : BitVec 64) :
    WorksJoint header models base allowed (fun _ _ => 544) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s loaded_ good det start own hid m hs prem
  let img := image base
  have l : Steps.keep.Loaded img plan E := loaded_
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, fp, _, blocks, _⟩, nz, lent, apart, _⟩ := prem
  have src : BlockGiven (cell 0 .update) E s m.blocks.1 := blocks.1
  have dst : BlockGiven (cell 1 .fill) E s m.blocks.2.1 := blocks.2.1
  have sep : ApartAll [] (cells s) := apart
  have left : Versions.Apart (below s 544) 544 s.regs.gpr[0] 8 := apartAt sep 0 1 (by simp [cells]) (by simp [cells]) (by decide) rfl
  have right : Versions.Apart (below s 544) 544 s.regs.gpr[1] 8 := apartAt sep 0 2 (by simp [cells]) (by simp [cells]) (by decide) rfl
  have both : Versions.Apart s.regs.gpr[0] 8 s.regs.gpr[1] 8 := apartAt sep 1 2 (by simp [cells]) (by simp [cells]) (by decide) rfl
  have stack : StackGiven (32 + 512) E s := lent (by decide : (544 : Nat) ≠ 0)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  obtain ⟨there, _, assume⟩ := assume nz
  refine RestFp.ends (all := cells s) (far := callback.far base own s) (more := []) (lands := [])
    start (startSnap s) fp fun low link => ?_
  refine enter l good det grant src left ?_
  intro slots effect
  exact across l good det own m src dst left right both stack there
    (fun v came due owe => (assume .call 0x5b8 (List.mem_singleton.mpr rfl) [] v came due owe nofun).1)
    low link slots effect (height img s) (copied img s) (callReg img s)

end OpenDoor.keep
end
