/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksMeet
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.ByteAccess
public import CertiFFI.Card.Entry.CallSafety.Finish
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
public import CertiFFI.Card.Entry.CallSafety.PlatformStruct

/-! `void move(struct pt *d, const struct pt *s) { *d = *s; }`, where `d = s` is permitted, written by hand as `ldp`, `stp`, `ret`.
gcc 13.3 gives the same three instructions with x2 and x3.
It shows: the header rule `easy` accepts two struct pointers that may be equal, and the right program gets a certificate. `MoveFalse` has the wrong one.
It also shows one whole call with `d = s` that meets every premise of the claim: `satisfiable_same`; `works_same` gives its run. -/
@[expose] public noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Platform.Linked (Mapping mappingFor valid outputEnv)
set_option autoImplicit false
set_option maxRecDepth 20000
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory.MoveDemo

/-! ## The program -/
/-- `ldp x8, x9, [x1]` -/
def load : LoadStore.LdpOffset.Fields := ⟨1#1, 0#7, 9#5, 1#5, 8#5⟩
/-- `stp x8, x9, [x0]` -/
def store : LoadStore.StpOffset.Fields := ⟨1#1, 0#7, 9#5, 0#5, 8#5⟩
def code : Code where
  pc := 0x80001000#64
  text :=
    { entry := 0#64
      count := 3
      words := fun i => match i with | 0 => 0xa9402428#32 | 1 => 0xa9002408#32 | _ => 0xd65f03c0#32
      op := fun i => match i with | 0 => .ldp load | 1 => .stp store | _ => .ret ⟨30#5⟩
      flow := fun i => match i with | 0 => .next 1 | 1 => .next 2 | _ => .indirect 30#5 }
  width := fun i => match i with | 0 => 8 | 1 => 8 | _ => 1

/-! ## Header and model -/
abbrev pt : List Part := [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩]
abbrev dst : Block := ⟨.reg 0, 16, 8, pt, .fill, false, false⟩
abbrev src : Block := ⟨.reg 1, 16, 8, pt, .read, false, false⟩
abbrev both : List (Nat × Nat × Meet) := [(1, 2, .same)]
abbrev value : State → Ins [dst, src] → Rows [] → Answer.void.Value × Outs [dst, src] × Results [] :=
  fun _ xs _ => ((), (xs.2.1, (), ()), ())

theorem words : (List.range 3).map code.text.words = [0xa9402428, 0xa9002408, 0xd65f03c0] := by decide

/-! ## The two numbers of a struct -/
def one (x : Contents pt) : BitVec 64 := let v : Vector (BitVec 64) 1 := x.1; v[0]
def two (x : Contents pt) : BitVec 64 := let v : Vector (BitVec 64) 1 := x.2.1; v[0]
theorem at_zero (p : BitVec 64) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

theorem numbers {V : Bytes} {p : BitVec 64} {x : Contents pt} (h : Holds V p pt x) :
    Versions.wordView V p 8 (one x) ∧ Versions.wordView V (p + BitVec.ofNat 64 8) 8 (two x) := by
  have a : Versions.wordView V (p + BitVec.ofNat 64 0) 8 (one x) := h.1 0 (by decide)
  rw [at_zero] at a
  exact ⟨a, h.2.1 0 (by decide)⟩
theorem holds_of {V : Bytes} {p : BitVec 64} {x : Contents pt} (a : Versions.wordView V p 8 (one x))
    (b : Versions.wordView V (p + BitVec.ofNat 64 8) 8 (two x)) : Holds V p pt x := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, trivial⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    show Versions.wordView V (p + BitVec.ofNat 64 0) 8 (one x)
    rw [at_zero]
    exact a
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact b

/-! ## The run: load both numbers, store both, return -/
/-- The areas of the claim: no stack, `*d`, `*s`. -/
abbrev here (s : State) : List Area := [⟨true, below s 0, 0⟩, ⟨true, dst.base s, 16⟩, ⟨false, src.base s, 16⟩]
theorem dst_here (s : State) : (⟨true, dst.base s, 16⟩ : Area) ∈ here s := List.Mem.tail _ (List.Mem.head _)
theorem src_here (s : State) : (⟨false, src.base s, 16⟩ : Area) ∈ here s := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- The registers after the load. -/
def after (g : Vector (BitVec 64) 31) (a b : BitVec 64) : Vector (BitVec 64) 31 := (g.setIfInBounds 8 a).setIfInBounds 9 b
theorem after_other (g : Vector (BitVec 64) 31) (a b : BitVec 64) {j : Nat} (hj : j < 31) (n8 : j ≠ 8) (n9 : j ≠ 9) :
    (after g a b)[j] = g[j] := by
  simp only [after, Vector.getElem_setIfInBounds, Ne.symm n8, Ne.symm n9, ↓reduceIte]
theorem after_8 (g : Vector (BitVec 64) 31) (a b : BitVec 64) : (after g a b)[8] = a := by
  simp [after]
theorem after_9 (g : Vector (BitVec 64) 31) (a b : BitVec 64) : (after g a b)[9] = b := by
  simp [after]
theorem base_is (g : Vector (BitVec 64) 31) (sp : BitVec 64) (r : BitVec 5) (h : r.toNat < 31) : baseOf g sp r = g[r.toNat] := by
  simp only [baseOf, IsaWitness.Release.Export.KitL1.rd64G, Nat.ne_of_lt h, ↓reduceIte, Vector.getElem?_eq_getElem h, Option.getD_some]

def snap0 (s : State) : StateSnap := ⟨s.regs.gpr, s.regs.SP_EL0, none, memory s⟩
def snap1 (s : State) (x : Contents pt) : StateSnap := ⟨after s.regs.gpr (one x) (two x), s.regs.SP_EL0, none, memory s⟩
/-- After a store of the 16 bytes `v` at `d`. -/
def snap2 (s : State) (x : Contents pt) (v : BitVec (16 * 8)) : StateSnap :=
  ⟨after s.regs.gpr (one x) (two x), s.regs.SP_EL0, none, patch (memory s) (dst.base s) 16 (fun j => v.extractLsb' (8 * j) 8)⟩

theorem fine : [0, 1].all (fun i => wordContinuesOk (code.text.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (code.text.words i)) = true := by
  decide +kernel
theorem load_offset : LoadStore.LdpOffset.offset load = 0#64 := by decide +kernel
theorem store_offset : LoadStore.StpOffset.offset store = 0#64 := by decide +kernel
theorem load_size : 2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdpOffset.dsz load) = 16 := by decide +kernel
theorem store_size : 2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpOffset.dsz store) = 16 := by decide +kernel
theorem load_shape : shape (.ldp load) = .memory ⟨1#5, 0#64, 16, false, none⟩ := by
  show Shape.memory ⟨1#5, LoadStore.LdpOffset.offset load, 2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdpOffset.dsz load), false, none⟩ = _
  rw [load_offset, load_size]
theorem store_shape : shape (.stp store) = .memory ⟨0#5, 0#64, 16, true, none⟩ := by
  show Shape.memory ⟨0#5, LoadStore.StpOffset.offset store, 2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpOffset.dsz store), true, none⟩ = _
  rw [store_offset, store_size]
theorem next0 : Layout.pc code.pc code.text 0 + 4#64 = Layout.pc code.pc code.text 1 := by decide
theorem next1 : Layout.pc code.pc code.text 1 + 4#64 = Layout.pc code.pc code.text 2 := by decide
theorem load_address (s : State) : baseOf s.regs.gpr s.regs.SP_EL0 1#5 + 0#64 = src.base s := by
  rw [BitVec.add_zero, base_is _ _ _ (by decide)]; rfl
theorem store_address (s : State) (a b : BitVec 64) : baseOf (after s.regs.gpr a b) s.regs.SP_EL0 0#5 + 0#64 = dst.base s := by
  rw [BitVec.add_zero, base_is _ _ _ (by decide)]
  exact after_other s.regs.gpr a b (j := 0) (by decide) (by decide) (by decide)
theorem not_sp {sp : BitVec 64} {r : BitVec 5} (h : r.toNat ≠ 31) : stackOK sp r := fun e => absurd e h

variable {plan : AccessPlan} {E : Env} {s : State}

theorem load_step (loaded : Layout.Placed plan E code.pc code.text code.width) (good : E.Safe) (det : CodeDet E.code)
    {x : Contents pt} (given : BlockGiven src E s x) :
    RecordedContractN plan E (InAreas (here s)) 1 (Layout.pc code.pc code.text 0) (Layout.pc code.pc code.text 1)
      (atSnap s (snap0 s)) (atSnap s (snap1 s x)) := by
  have grant : Access.ReadGrant s (src.base s) 16 := (given.read (Or.inl rfl)).1
  have pair := numbers (given.holds (Or.inl rfl))
  have read : ReadOK s (memory s) (src.base s) 16 (IsaWitness.Release.Export.SvebM1b.pair16 (one x) (two x)) := grant.readOK (WriteGen.two_longs pair.1 pair.2)
  have span := given.span (al := 8) (src_here s) (off := 0) (n := 16) (by decide) (by decide) (by decide)
  rw [at_zero] at span
  have row := loaded.instruction (i := 0) (by decide) (op := .ldp load) rfl
  have valid := loaded.valid 0 (by decide)
  have go := continues_of_all fine 0 (by decide)
  have nr := nonRaiser_of_all fine 0 (by decide)
  have same : (Listing.Op.ldp load).encode = code.text.words 0 := valid.encoded
  have step : Timed 1 E (Layout.pc code.pc code.text 0) (Layout.pc code.pc code.text 1) (atSnap s (snap0 s)) (atSnap s (snap1 s x)) :=
    stepLdpXTimed (s₀ := s) (g := s.regs.gpr) (sp := s.regs.SP_EL0) (fl := none) (V := memory s) (lo := one x) (hi := two x)
      good det load (loaded.code 0 (by decide)) (loaded.code 1 (by decide)) go nr next0 valid.classified same rfl (by decide) (by decide)
      (by decide) (by rw [load_offset]; exact load_address s) (not_sp (by decide)) read
  have perm : (snap1 s x).V = (snap0 s).V ∧ ∃ d, ReadOK s (snap0 s).V (src.base s) 16 d := ⟨rfl, _, read⟩
  exact ByteAccess.recordIndexed (op := .ldp load) (align := 8) (rn := 1#5) (ix := none) (off := 0#64) (size := 16) (wr := false)
    (b := src.base s) row.2 det row.1 (by rw [same]; exact go) (by rw [same]; exact nr) load_shape (load_address s) (not_sp (by decide))
    (by decide) span perm step

theorem rename {pc next : BitVec 64} {P : State → Prop} {x : Contents pt} {v w : BitVec (16 * 8)} (e : v = w)
    (t : Timed 1 E pc next P (atSnap s (snap2 s x v))) : Timed 1 E pc next P (atSnap s (snap2 s x w)) := by
  subst e; exact t

theorem store_step (loaded : Layout.Placed plan E code.pc code.text code.width) (good : E.Safe) (det : CodeDet E.code)
    {x old : Contents pt} (given : BlockGiven dst E s old) :
    RecordedContractN plan E (InAreas (here s)) 1 (Layout.pc code.pc code.text 1) (Layout.pc code.pc code.text 2)
      (atSnap s (snap1 s x)) (atSnap s (snap2 s x (IsaWitness.Release.Export.SvebM1b.pair16 (one x) (two x)))) := by
  have write : WriteNormalOK E s (dst.base s) 16 := (given.write (by decide)).writeNormalOK
  have span := given.span (al := 8) (dst_here s) (off := 0) (n := 16) (by decide) (by decide) (by decide)
  rw [at_zero] at span
  have row := loaded.instruction (i := 1) (by decide) (op := .stp store) rfl
  have valid := loaded.valid 1 (by decide)
  have go := continues_of_all fine 1 (by decide)
  have nr := nonRaiser_of_all fine 1 (by decide)
  have same : (Listing.Op.stp store).encode = code.text.words 1 := valid.encoded
  have data := IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen.two_x (IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen.half_x (after s.regs.gpr (one x) (two x)) 8#5 (by decide) (after_8 _ _ _))
    (IsaWitness.Release.Export.Entry.CallSafety.Claim.Memory.WriteGen.half_x (after s.regs.gpr (one x) (two x)) 9#5 (by decide) (after_9 _ _ _))
  have step := rename (s := s) (x := x) data
    (stepStpXHalfTimed (s₀ := s) (g := after s.regs.gpr (one x) (two x)) (sp := s.regs.SP_EL0) (fl := none) (V := memory s)
      (b := dst.base s) good det store (loaded.code 1 (by decide)) (loaded.code 2 (by decide)) go nr next1 valid.classified same rfl
      (by decide) (by rw [store_offset]; exact store_address s _ _) (not_sp (by decide)) write (beq_iff_eq.mpr given.aligned))
  exact ByteAccess.recordIndexed (op := .stp store) (align := 8) (rn := 0#5) (ix := none) (off := 0#64) (size := 16) (wr := true)
    (b := dst.base s) row.2 det row.1 (by rw [same]; exact go) (by rw [same]; exact nr) store_shape (store_address s _ _)
    (not_sp (by decide)) (by decide) span write step

/-- The whole run. It needs nothing about how `d` and `s` lie: both numbers are loaded before the first store. -/
theorem runs (loaded : Layout.Placed plan E code.pc code.text code.width) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (Layout.pc code.pc code.text 0) s) {x old : Contents pt} (d : BlockGiven dst E s old) (c : BlockGiven src E s x)
    (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    ∃ t, Run E 3 s t ∧ Recorded plan E (InAreas (here s)) 3 s t ∧ t.regs._PC = E.ret ∧
      atSnap s (snap2 s x (IsaWitness.Release.Export.SvebM1b.pair16 (one x) (two x))) t := by
  obtain ⟨u, run, cursor, snap, log⟩ := (load_step loaded good det c).seq (store_step loaded good det d) s start (WriteGen.startSnap s)
  exact Finish.atRet (i := 2) loaded good det (by decide) run cursor snap log low lr
    (after_other s.regs.gpr _ _ (j := 30) (by decide) (by decide) (by decide)) (fun _ h => h) rfl

/-! ## One ordinary call: `s` = 2^32 holds 1 and 2, `d` = 2^32 + 16 -/
abbrev srcAt : Nat := 0x100000000
abbrev dstAt : Nat := 0x100000010
abbrev retAt : BitVec 64 := 0x80001100#64
abbrev sites : List Nat := [0x80001000, 0x80001004, 0x80001008]
def image (i : Nat) : BitVec 8 :=
  if 0x80001000 ≤ i ∧ i < 0x8000100c then code.text.byte (i - 0x80001000)
  else if i = 0x100000000 then 1#8 else if i = 0x100000008 then 2#8 else 0#8
def registers : Vector (BitVec 64) 31 := Vector.ofFn fun i =>
  if i.val = 0 then BitVec.ofNat 64 dstAt else if i.val = 1 then BitVec.ofNat 64 srcAt else if i.val = 30 then retAt else 0#64
abbrev machine : SynCore.Input := ⟨image, registers, 0x100001000#64, false, 0#2⟩
attribute [local instance] machine
/-- The pages of the code and of the data. Only the data page may be written. -/
def pages : Mapping := mappingFor sites srcAt [0x100000]
abbrev world : Env := outputEnv image sites retAt dstAt 16
abbrev first : State := Platform.Linked.state pages (BitVec.ofNat 64 0x80001000)
abbrev access : AccessPlan := Layout.plan (fun _ => code.pc) (fun _ => code.width) [code.text]

theorem machine_checks : (valid pages image sites retAt && (pages.outputOK dstAt 16 && pages.rangeOK srcAt 16)) = true := by decide +kernel
theorem code_ok : valid pages image sites retAt = true := (Bool.and_eq_true_iff.mp machine_checks).1
theorem dst_ok : pages.outputOK dstAt 16 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp machine_checks).2).1
theorem src_ok : pages.rangeOK srcAt 16 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp machine_checks).2).2

theorem world_safe : world.Safe := Platform.Linked.outputSafe code_ok (by decide) (by decide)
theorem world_det : CodeDet world.code := Platform.Linked.det code_ok
theorem code_links : Platform.Linked.linked image sites (Layout.pc code.pc code.text) code.text.words 3 = true := by decide +kernel
theorem code_fits : Layout.fits (fun _ => code.pc) [code.text] = true := by decide +kernel
theorem code_rows : Layout.rowsOK code.text code.width = true := by decide +kernel
theorem world_code : Layout.Placed access world code.pc code.text code.width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => code.width) (ts := [code.text]) code_fits (List.Mem.head _)
    (Platform.Linked.links (ret := retAt) code_links) code_rows
theorem world_start : At world (Layout.pc code.pc code.text 0) first := by
  rw [show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x80001000 by decide]
  exact Platform.Linked.initialAt (d := machine) rfl code_ok (i := 0x80001000) (List.Mem.head _)

theorem first_registers : first.regs.gpr = registers := rfl
theorem dst_place : dst.base first = BitVec.ofNat 64 dstAt := by
  show reg 64 first.regs.gpr 0 = _
  rw [first_registers]; decide +kernel
theorem src_place : src.base first = BitVec.ofNat 64 srcAt := by
  show reg 64 first.regs.gpr 1 = _
  rw [first_registers]; decide +kernel
theorem first_link : first.regs.gpr[30] = world.ret := by
  show registers[30] = retAt
  decide +kernel

/-- What `*s` holds in this call. `*d` is only written, so its old contents do not matter. -/
def held : Contents pt := (#v[1#64], #v[2#64], ())
theorem held_word (a : Nat) (v : BitVec 64) (lo : srcAt ≤ a) (hi : a + 8 ≤ srcAt + 16)
    (eq : ∀ j : Fin 8, image (a + j.val) = v.extractLsb' (8 * j.val) 8) : Versions.wordView (memory first) (BitVec.ofNat 64 a) 8 v :=
  (Platform.Linked.readElement (d := machine) pages (BitVec.ofNat 64 0x80001000) a 8 v rfl (WriteGen.range_part src_ok lo hi) eq).bytes
theorem src_given : BlockGiven src world first held := by
  have place := src_place
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun w => absurd rfl w⟩
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]
    exact Platform.Linked.structRead (d := machine) pages (BitVec.ofNat 64 0x80001000) srcAt 16 rfl src_ok
  · rw [place]
    exact holds_of (held_word srcAt 1#64 (by decide) (by decide) (by decide +kernel))
      (held_word (srcAt + 8) 2#64 (by decide) (by decide) (by decide +kernel))
  · exact valid_free pt (by decide) held
theorem dst_grant : Access.WriteGrant world first (BitVec.ofNat 64 dstAt) 16 := by
  have whole : WriteNormalOK world first (BitVec.ofNat 64 dstAt) 16 :=
    Platform.Linked.Mapping.outputWindow (d := machine) (BitVec.ofNat 64 0x80001000) dst_ok dstAt 16 (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  have byte : WriteNormalOK world first (BitVec.ofNat 64 (dstAt + j)) 1 :=
    Platform.Linked.Mapping.outputWindow (d := machine) (BitVec.ofNat 64 0x80001000) dst_ok (dstAt + j) 1 (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.succ_le_of_lt hj) dstAt)
  rw [BitVec.ofNat_add] at byte
  exact byte.access
theorem dst_given : BlockGiven dst world first held := by
  have place := dst_place
  refine ⟨?_, ?_, ?_, fun r => absurd r (by decide), fun _ => ?_⟩
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]; exact dst_grant

/-- With `d` and `s` apart, the areas are apart, whatever `meet` says and whether they are written or not. -/
theorem apart_here (meet : List (Nat × Nat × Meet)) {s : State} (v w : Bool) (h : Versions.Apart (dst.base s) 16 (src.base s) 16) :
    ApartAll meet [⟨true, below s 0, 0⟩, ⟨v, dst.base s, 16⟩, ⟨w, src.base s, 16⟩] := by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · exact Or.inr (Or.inl h)
theorem first_apart : Versions.Apart (dst.base first) 16 (src.base first) 16 := by
  rw [dst_place, src_place]
  unfold Versions.Apart
  decide +kernel

/-! ## The statements -/
/-- The new rule accepts this header, and there is no pair that the message must name. -/
theorem accepted : easy [dst, src] [] both 0 = true ∧ doubtful [dst, src] [] both 0 = [] := ⟨by decide +kernel, by decide +kernel⟩

/-- A call with `d = s` meets the condition on overlapping areas. It does not show that a whole covered call with `d = s` exists. -/
theorem same_covered {s : State} (e : arg 64 s 0 = arg 64 s 1) :
    ApartAll both [⟨true, below s 0, 0⟩, ⟨true, dst.base s, 16⟩, ⟨false, src.base s, 16⟩] := by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · exact Or.inr (Or.inr (Or.inl ⟨List.Mem.head _, e, rfl⟩))

theorem satisfiable : Satisfiable code [] [dst, src] [] [] both (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  refine ⟨access, world, first, (held, held, ()), (), ?_⟩
  intro n data
  have d_far : 2^32 ≤ (dst.base first).toNat := by rw [dst_place]; decide
  have s_far : 2^32 ≤ (src.base first).toNat := by rw [src_place]; decide
  have each (P : Area → Prop) (a : P ⟨true, dst.base first, 16⟩) (b : P ⟨false, src.base first, 16⟩) : ∀ c ∈ data, P c := by
    intro c m
    have m : c ∈ [(⟨true, dst.base first, 16⟩ : Area), ⟨false, src.base first, 16⟩] := m
    rcases List.mem_cons.mp m with rfl | m
    · exact a
    · rw [List.mem_singleton.mp m]; exact b
  exact ⟨world_code, world_safe, world_det, world_start, by decide, first_link, fun _ h => (nomatch h), ⟨dst_given, src_given, trivial⟩,
    trivial, trivial, (by decide : (0x100001000#64).toNat % 16 = 0), fun h => absurd rfl h, rfl,
    each (fun a => 0 < a.size) (by decide : 0 < 16) (by decide : 0 < 16), apart_here both true false first_apart, apart_here _ true true first_apart,
    each (fun a => 2^32 ≤ a.start.toNat) d_far s_far, (by decide : 16 + (16 + 0) < 2^32), trivial⟩

/-! ### One whole call with `d = s`: the same code and pages, but x0 = x1 = 2^32, and the function may write there -/
abbrev same_registers : Vector (BitVec 64) 31 := registers.set 0 (BitVec.ofNat 64 srcAt)
abbrev same_machine : SynCore.Input := ⟨image, same_registers, 0x100001000#64, false, 0#2⟩
abbrev same_world : Env := outputEnv image sites retAt srcAt 16
abbrev same_first : State := @Platform.Linked.state same_machine pages (BitVec.ofNat 64 0x80001000)

theorem same_ok : pages.outputOK srcAt 16 = true := by decide +kernel
theorem same_dst : dst.base same_first = BitVec.ofNat 64 srcAt := by
  show reg 64 same_registers 0 = _
  decide +kernel
theorem same_src : src.base same_first = BitVec.ofNat 64 srcAt := by
  show reg 64 same_registers 1 = _
  decide +kernel
theorem same_word (a : Nat) (v : BitVec 64) (lo : srcAt ≤ a) (hi : a + 8 ≤ srcAt + 16)
    (eq : ∀ j : Fin 8, image (a + j.val) = v.extractLsb' (8 * j.val) 8) : Versions.wordView (memory same_first) (BitVec.ofNat 64 a) 8 v :=
  (Platform.Linked.readElement (d := same_machine) pages (BitVec.ofNat 64 0x80001000) a 8 v rfl (WriteGen.range_part src_ok lo hi) eq).bytes
theorem same_src_given : BlockGiven src same_world same_first held := by
  have place := same_src
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun w => absurd rfl w⟩
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]
    exact Platform.Linked.structRead (d := same_machine) pages (BitVec.ofNat 64 0x80001000) srcAt 16 rfl src_ok
  · rw [place]
    exact holds_of (same_word srcAt 1#64 (by decide) (by decide) (by decide +kernel))
      (same_word (srcAt + 8) 2#64 (by decide) (by decide) (by decide +kernel))
  · exact valid_free pt (by decide) held
theorem same_grant : Access.WriteGrant same_world same_first (BitVec.ofNat 64 srcAt) 16 := by
  have whole : WriteNormalOK same_world same_first (BitVec.ofNat 64 srcAt) 16 :=
    Platform.Linked.Mapping.outputWindow (d := same_machine) (BitVec.ofNat 64 0x80001000) same_ok srcAt 16 (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  have byte : WriteNormalOK same_world same_first (BitVec.ofNat 64 (srcAt + j)) 1 :=
    Platform.Linked.Mapping.outputWindow (d := same_machine) (BitVec.ofNat 64 0x80001000) same_ok (srcAt + j) 1 (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.succ_le_of_lt hj) srcAt)
  rw [BitVec.ofNat_add] at byte
  exact byte.access
theorem same_dst_given : BlockGiven dst same_world same_first held := by
  have place := same_dst
  refine ⟨?_, ?_, ?_, fun r => absurd r (by decide), fun _ => ?_⟩
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]; decide
  · rw [place]; exact same_grant
theorem same_start : At same_world (Layout.pc code.pc code.text 0) same_first := by
  rw [show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x80001000 by decide]
  exact Platform.Linked.initialAt (d := same_machine) rfl code_ok (i := 0x80001000) (List.Mem.head _)
theorem same_link : same_first.regs.gpr[30] = same_world.ret := by
  show same_registers[30] = retAt
  decide +kernel

/-- One whole call with `d = s` meets every premise of `Works`, and it is `Ordinary`. The form is that of `Satisfiable` without its demand that
different pointers lie apart: that demand is no premise of the claim, and it cannot hold here. -/
theorem satisfiable_same : ∃ (plan : AccessPlan) (E : Env) (s : State) (xs : Ins [dst, src]) (ys : Rows []),
    let n : Nat := 0
    let data := areas s [dst, src] xs ++ arrayAreas s [] ys
    arg 64 s 0 = arg 64 s 1 ∧
    Loaded plan E [code] ∧ E.Safe ∧ CodeDet E.code ∧ At E (Layout.pc code.pc code.text 0) s ∧ E.ret.toNat < 2^55 ∧
    s.regs.gpr[30] = E.ret ∧ (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) ∧ All E s [dst, src] xs ∧ Supply E s [] ys ∧ True ∧
    s.regs.SP_EL0.toNat % 16 = 0 ∧ (n ≠ 0 → StackGiven n E s) ∧ (∀ a ∈ data, 0 < a.size) ∧
    ApartAll both (⟨true, below s n, n⟩ :: data) ∧ Ordinary [dst, src] [] s xs ys := by
  refine ⟨access, same_world, same_first, (held, held, ()), (), ?_⟩
  intro n data
  have equal : arg 64 same_first 0 = arg 64 same_first 1 := same_dst.trans same_src.symm
  have d_far : 2^32 ≤ (dst.base same_first).toNat := by rw [same_dst]; decide
  have s_far : 2^32 ≤ (src.base same_first).toNat := by rw [same_src]; decide
  have each (P : Area → Prop) (a : P ⟨true, dst.base same_first, 16⟩) (b : P ⟨false, src.base same_first, 16⟩) : ∀ c ∈ data, P c := by
    intro c m
    have m : c ∈ [(⟨true, dst.base same_first, 16⟩ : Area), ⟨false, src.base same_first, 16⟩] := m
    rcases List.mem_cons.mp m with rfl | m
    · exact a
    · rw [List.mem_singleton.mp m]; exact b
  have loaded : Layout.Placed access same_world code.pc code.text code.width :=
    ⟨world_code.code, world_code.planAt, world_code.positive, world_code.valid⟩
  exact ⟨equal, loaded, Platform.Linked.outputSafe code_ok (by decide) (by decide), Platform.Linked.det code_ok, same_start, by decide,
    same_link, fun _ h => (nomatch h), ⟨same_dst_given, same_src_given, trivial⟩, trivial, trivial,
    (by decide : (0x100001000#64).toNat % 16 = 0), fun h => absurd rfl h,
    each (fun a => 0 < a.size) (by decide : 0 < 16) (by decide : 0 < 16), same_covered equal,
    each (fun a => 2^32 ≤ a.start.toNat) d_far s_far, (by decide : 16 + (16 + 0) < 2^32), trivial⟩

/-- Sixteen bytes that hold a pair hold its two numbers. -/
theorem halves {V : Bytes} {p a b : BitVec 64} (h : Versions.wordView V p 16 (IsaWitness.Release.Export.SvebM1b.pair16 a b)) :
    Versions.wordView V p 8 a ∧ Versions.wordView V (p + BitVec.ofNat 64 8) 8 b := by
  have lo : Versions.wordView V (p + BitVec.ofNat 64 0) 8 ((IsaWitness.Release.Export.SvebM1b.pair16 a b).extractLsb' 0 64) := h.lane 0 8 (by decide)
  have hi : Versions.wordView V (p + BitVec.ofNat 64 8) 8 ((IsaWitness.Release.Export.SvebM1b.pair16 a b).extractLsb' 64 64) := h.lane 8 8 (by decide)
  rw [at_zero, WriteGen.two_x_lo] at lo
  rw [WriteGen.two_x_hi] at hi
  exact ⟨lo, hi⟩

/-- What the run leaves behind is what the model says. -/
theorem works : Works code [] [dst, src] [] [] both false 10 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) (some fun _ _ _ => 3) value := by
  intro plan E s loaded good det start _ xs given ys _ _ n all _ _ low lr
  obtain ⟨old, x, rest⟩ := xs
  obtain ⟨d, c, _⟩ := given
  obtain ⟨t, run, log, stop, snap⟩ := runs loaded good det start d c low lr
  refine ⟨t, run, log, stop, _, _, snap, ?_, trivial, fun _ h => (nomatch h), ?_, ?_, trivial⟩
  · intro j hj ten
    exact after_other s.regs.gpr _ _ hj (by omega) (by omega)
  · have eff := Versions.Effect.ofWord (memory s) (dst.base s) 16 (IsaWitness.Release.Export.SvebM1b.pair16 (one x) (two x))
    exact (OthersUnchanged.start s (here s)).store (dst_here s) rfl (off := 0) (n := 16) (Nat.le_refl 16) (eff.atAddr (at_zero _).symm)
  · have stored := Versions.wordView.ofPatch (memory s) (dst.base s) 16 (IsaWitness.Release.Export.SvebM1b.pair16 (one x) (two x)) (by decide)
    have both_halves := halves stored
    have full : ∀ j < 16, inPart pt j := fun j hj =>
      coveredBy_at (ps := pt) (off := 0) (n := 16) (by decide) (Nat.zero_le j) (by omega)
    exact BlocksAfter.cons_fill (y := x) ⟨holds_of both_halves.1 both_halves.2, valid_free pt (by decide) x, fun _ j hj no => absurd (full j hj) no⟩
      (BlocksAfter.cons_read trivial)

/-- The right program does what the model says, for `d` apart from `s` and for `d = s`, and one ordinary call meets all premises. -/
theorem certified : Certified code [] [dst, src] [] [] both false 10 .void [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0
    (some fun _ _ _ => 3) value where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := satisfiable
  works := works

/-- The premises in `satisfiable_same` are all that `Works` asks for: with them the claim gives a run for a call with `d = s`. -/
theorem works_same : ∃ plan E s, arg 64 s 0 = arg 64 s 1 ∧
    ∃ t, Run E 3 s t ∧ Recorded plan E (InAreas (here s)) 3 s t ∧ t.regs._PC = E.ret := by
  obtain ⟨plan, E, s, xs, ys, same, loaded, safe, det, start, low, link, inputs, all, supply, allowed, _, stack, _, apart, _⟩ := satisfiable_same
  obtain ⟨t, path, log, stop, _⟩ := works plan E s loaded safe det start inputs xs all ys supply allowed stack apart low link
  exact ⟨plan, E, s, same, t, path, log, stop⟩

end CertiFFI.Card.Entry.CallSafety.Claim.Memory.MoveDemo
end
