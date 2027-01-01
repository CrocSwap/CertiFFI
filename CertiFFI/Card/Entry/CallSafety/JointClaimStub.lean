/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Entry.CallSafety.ByteAccess
import CertiFFI.Card.Entry.CallSafety.TransferOps
/-! Rules of the joint claim for the linker's four instructions between two functions of one file.
  `Rest.stub`      from the first word of the stub to the first word of the function
  `Rest.callStub`  from a `bl` to the stub, setting x30
  `Rest.jumpStub`  from a `b` to the stub, keeping x30
The slot comes from `links`, the destination from `lands`. No value of x16 or x17 is promised. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open IsaWitness.Forms.Impl.Forms IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- File offsets of the stub, slot and target, the two ADRP fields and the scaled LDR offset. -/
structure Stub where
  pos : Nat
  slot : Nat
  dst : Nat
  lo : BitVec 2
  hi : BitVec 19
  ix : BitVec 12

namespace Stub
variable (k : Stub)
def pageOp : AddressRelative.Adrp.Fields := ⟨k.lo, k.hi, 16⟩
def loadOp : LoadStore.LdrImmU.Fields := ⟨1#1, k.ix, 16, 17⟩
def addOp : AddSubImm.Fields := ⟨1, 16, 16, k.ix * 8, 0⟩
def ops : Nat → Listing.Op
  | 0 => .adrp k.pageOp
  | 1 => .ldrU k.loadOp
  | 2 => .addImm k.addOp
  | _ => .br ⟨17⟩
def text : Listing.Text := { entry := 0, count := 4, words := fun i => (k.ops i).encode, op := k.ops, flow := fun i => (k.ops i).indices i }
def width (i : Nat) : Nat := if i = 1 then 8 else 1
def site (base : BitVec 64) := Layout.pc (base + BitVec.ofNat 64 k.pos) k.text
def target (base : BitVec 64) := base + BitVec.ofNat 64 k.dst
def cell (base : BitVec 64) := base + BitVec.ofNat 64 k.slot
/-- Checked on the file numbers alone. The offset fits ADD and the load reads precisely the slot. -/
def check : Bool :=
  [0,1,2].all (fun i => wordContinuesOk (k.text.words i) && CardNoRetry.NonRaiserWord (k.text.words i)) &&
  decide (k.ix.toNat * 8 < 4096) && decide (k.slot % 8 = 0) &&
  decide (KitL1.addrRelU true (AddressRelative.Adrp.operands k.pageOp) (snapRegs (BitVec.ofNat 64 k.pos) (Vector.replicate 31 0#64) 0#64 0#4) + LoadStore.LdrImmU.offset k.loadOp = BitVec.ofNat 64 k.slot)

/-- The listing and the facts supplied by the joint claim. -/
structure Ready (plan : AccessPlan) (E : Env) (H : Header) (base : BitVec 64) (s : State) : Prop where
  loaded : Layout.Placed plan E (base + BitVec.ofNat 64 k.pos) k.text width
  numbers : k.check = true
  page : base.toNat % 4096 = 0
  file : FileData s base (H.tables base)
  linked : (k.slot, k.dst) ∈ H.links
  named : k.dst ∈ H.lands
  landing : H.landing base s
  there : ∃ w, E.code (k.target base) w
/-- Nothing that our function wrote so far has changed the slot: its bytes are still the loader's. -/
def Untouched (base : BitVec 64) (s : State) (V : Bytes) :=
  ∀ q, bytes (k.cell base) 8 q → V q = memory s q
end Stub

variable {plan : AccessPlan} {E : Env} {H : Header} {base : BitVec 64} {s : State} {k : Stub} {a : StateSnap}
variable {hid : Hidden H.guard} {n : Nat} {m : H.Held} {extra : List Area} {fars : List Far} {Done : History → State → Prop} {h : History}
local notation "regionP" => InAreas (H.allAreas base s hid n m ++ extra)
local notation "places" => H.lands.map (base + BitVec.ofNat 64 ·)

/-- Read the loader's eight bytes, wherever the slot stands in the list. -/
theorem Stub.Ready.read (r : k.Ready plan E H base s) {V : Bytes} (same : k.Untouched base s V) :
    CertiFFI.Card.Interrupt.SpanAt regionP (k.cell base) 8 8 ∧ ReadOK s V (k.cell base) 8 (k.target base) := by
  let c : Constant := ⟨k.slot, bytes8 (k.target base)⟩
  have hc : c ∈ H.tables base := List.mem_append_left _ (List.mem_map_of_mem r.linked)
  have area : (⟨false, c.start base, c.bytes.length⟩ : Area) ∈ H.allAreas base s hid n m ++ extra :=
    List.mem_append_left _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (mem_constantAreas hc)))))))
  have mod : k.slot % 8 = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r.numbers).1).2
  have al : (c.start base + BitVec.ofNat 64 0).toNat % 8 = 0 := by
    change (base + BitVec.ofNat 64 k.slot + 0#64).toNat % 8 = 0
    rw [BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := r.page
    omega
  have span := r.file.span hc area (by change 0 + 8 ≤ 8; decide) al
  have got := r.file.entry hc (k := 8) (n := 1) (i := 0) rfl (by decide) (V := V) same
  rw [show c.word (8 * 0) 8 = k.target base from bytes8_word _ _] at got
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl, BitVec.add_zero] at got
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at span
  exact ⟨span, got⟩

/-- Over ADRP, LDR, ADD and BR. The continuation may rely on every general register except x16 and x17. -/
theorem Rest.stub (good : E.Safe) (det : CodeDet E.code) (r : k.Ready plan E H base s) (same : k.Untouched base s a.V)
    (rest : ∀ g : Vector (BitVec 64) 31, (∀ j (hj : j < 31), j ≠ 16 → j ≠ 17 → g[j] = a.g[j]) →
      Rest plan E regionP fars Done s h (k.target base) ⟨g, a.sp, none, a.V⟩ places) :
    Rest plan E regionP fars Done s h (k.site base 0) a places := by
  have ok := r.numbers
  simp only [Stub.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨words, _⟩, _⟩, address⟩ := ok
  have hw := continues_of_all (words := k.text.words) words
  have nr := nonRaiser_of_all (words := k.text.words) words
  have l := r.loaded
  let x := KitL1.addrRelU true (AddressRelative.Adrp.operands k.pageOp) (snapRegs (k.site base 0) a.g a.sp 0#4)
  let b : StateSnap := { a with g := a.g.setIfInBounds 16 x }
  let c : StateSnap := { b with g := b.g.setIfInBounds 17 (IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth (k.target base))) }
  let y := (KitL1.addSubImmU false k.addOp (snapRegs (k.site base 2) c.g c.sp 0#4)).1
  let d : StateSnap := { c with g := c.g.setIfInBounds 16 y }
  have addr : baseOf b.g b.sp 16 + LoadStore.LdrImmU.offset k.loadOp = k.cell base := by
    change (a.g.setIfInBounds 16 x)[16] + _ = _
    rw [Vector.getElem_setIfInBounds_self]
    have pc : k.site base 0 = base + BitVec.ofNat 64 k.pos := by simp [Stub.site, Layout.pc, Stub.text]
    unfold x
    rw [pc, adrp_base r.page, BitVec.add_assoc, address]
    rfl
  refine Rest.own (n := 3) (next := k.site base 3) (after := d) ?_ ?_
  · intro u cur snap
    have nxt : ∀ i, k.site base i + 4#64 = k.site base (i+1) := by
      intro i
      simp [Stub.site, Layout.pc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    have st := stepAdrpTimed good det (s₀ := s) (g := a.g) (sp := a.sp) (fl := a.fl) (V := a.V) k.pageOp
      (l.code 0 (show 0 < 4 by decide)) (l.code 1 (show 1 < 4 by decide)) (hw 0 (by decide)) (nr 0 (by decide)) (nxt 0) (l.valid 0 (show 0 < 4 by decide)).classified rfl
    obtain ⟨v, _, r0, atV, sv⟩ := st u cur snap
    have h0 := Recorded.noData (P := regionP) r0 det cur (op := k.ops 0) (l.code 0 (show 0 < 4 by decide)) (l.planAt 0 (show 0 < 4 by decide)) (hw 0 (by decide)).ne (nr 0 (by decide)) rfl
    obtain ⟨span, read⟩ := r.read (hid := hid) (n := n) (m := m) (extra := extra) same
    have ld := stepLdrUTimed good det (s₀ := s) (g := b.g) (sp := b.sp) (fl := b.fl) (V := b.V) (b := k.cell base) (pc := k.site base 1) (nextPC := k.site base 2)
      (w := k.text.words 1) (nextW := k.text.words 2) k.loadOp
    have size : LoadStore.LdrImmU.dsz k.loadOp = 64 := rfl
    rw [size] at ld
    have load := ld (k.target base)
      (l.code 1 (show 1 < 4 by decide)) (l.code 2 (show 2 < 4 by decide)) (hw 1 (by decide)) (nr 1 (by decide)) (nxt 1) (l.valid 1 (show 1 < 4 by decide)).classified rfl
      (by change (17 : Nat) ≠ 31; decide) addr (fun h => absurd h (by change (16 : Nat) ≠ 31; decide)) (.inr (.inr (.inr (.inl rfl)))) read (beq_iff_eq.mpr span.aligned)
    have step := ByteAccess.recordAt (scope := regionP) (s := s) (a := b) (z := c) (rn := 16) (ix := none) (wr := false) (size := 8) (off := LoadStore.LdrImmU.offset k.loadOp) (b := k.cell base)
      (l.planAt 1 (show 1 < 4 by decide)) det (l.code 1 (show 1 < 4 by decide)) (hw 1 (by decide)) (nr 1 (by decide))
      (by change shape (.ldrU k.loadOp) = _; simp only [shape, size]; rfl) addr (fun h => absurd h (by decide)) (show 0 < 8 by decide) span ⟨rfl, k.target base, read⟩ load
    obtain ⟨w, r1, atW, sw, h1⟩ := step v atV sv
    have add := stepAddGprTimed good det (s₀ := s) (g := c.g) (sp := c.sp) (fl := c.fl) (V := c.V) k.addOp
      (l.code 2 (show 2 < 4 by decide)) (l.code 3 (show 3 < 4 by decide)) (hw 2 (by decide)) (nr 2 (by decide)) (nxt 2) (by change 16 < 31; decide) (l.valid 2 (show 2 < 4 by decide)).classified rfl
    obtain ⟨z, _, r2, atZ, sz⟩ := add w atW sw
    have h2 := Recorded.noData (P := regionP) r2 det atW (op := k.ops 2) (l.code 2 (show 2 < 4 by decide)) (l.planAt 2 (show 2 < 4 by decide)) (hw 2 (by decide)).ne (nr 2 (by decide)) rfl
    exact ⟨z, (r0.append r1).append r2, atZ, sz, (h0.append h1).append h2⟩
  have holds : d.g[17] = k.target base := by
    simp only [d, c]
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact Transfer.loadX _
  refine Rest.landBr (rn := 17#5) good det (l.code 3 (show 3 < 4 by decide)) (l.planAt 3 (show 3 < 4 by decide)) r.there (by decide) holds (List.mem_map_of_mem r.named) (r.landing _ r.named) ?_
  refine rest d.g fun j hj ne16 ne17 => ?_
  simp (disch := omega) only [d, c, b, Vector.getElem_setIfInBounds_ne]

/-- Over a BL and the stub. The link points just past the BL. -/
theorem Rest.callStub {pc : BitVec 64} (good : E.Safe) (det : CodeDet E.code) (r : k.Ready plan E H base s)
    (row : Return.CallRow plan E pc (k.site base 0)) (same : k.Untouched base s a.V)
    (rest : ∀ g : Vector (BitVec 64) 31, (∀ j (hj : j < 31), j ≠ 30 → j ≠ 16 → j ≠ 17 → g[j] = a.g[j]) → g[30] = pc + 4#64 →
      Rest plan E regionP fars Done s h (k.target base) ⟨g, a.sp, none, a.V⟩ places) :
    Rest plan E regionP fars Done s h pc a places := by
  refine Rest.own (n := 1) (next := k.site base 0) (after := Return.link pc a) (fun u here snap => ?_) ?_
  · obtain ⟨v, ent⟩ := Return.enter good det row ⟨(Run.refl E u).toSysRun, here, ⟨.refl _, snap.2⟩⟩
    exact ⟨v, ent.run, ent.cursor, ⟨snap.1.trans ent.snap.1, ent.snap.2⟩, ent.log⟩
  refine Rest.stub good det r same fun g regs => rest g (fun j hj ne x y => (regs j hj x y).trans (Return.link_arg pc a ⟨j, hj⟩ ne)) ?_
  exact (regs 30 (by decide) (by decide) (by decide)).trans (Return.link_lr pc a)

/-- Over a plain B and the stub. The original link survives. -/
theorem Rest.jumpStub {p : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i : Nat}
    (good : E.Safe) (det : CodeDet E.code) (r : k.Ready plan E H base s) (caller : Layout.Placed plan E p t width)
    (ok : KnownCall.tailOK p t i (k.site base 0) = true) (same : k.Untouched base s a.V)
    (rest : ∀ g : Vector (BitVec 64) 31, (∀ j (hj : j < 31), j ≠ 16 → j ≠ 17 → g[j] = a.g[j]) →
      Rest plan E regionP fars Done s h (k.target base) ⟨g, a.sp, none, a.V⟩ places) :
    Rest plan E regionP fars Done s h (Layout.pc p t i) a places := by
  refine Rest.known fun u here snap => ?_
  obtain ⟨v, moved, log, atV, sv⟩ := jumpOut (scope := regionP) caller (r.loaded.fetch (i := 0) (show 0 < 4 by decide)) good det ok here snap
  exact ⟨1, v, _, _, moved, log, atV, sv, Rest.stub good det r same rest⟩

/-- WRONG CASE: the eight bytes at entry give another address. The file cannot supply this link. -/
theorem not_stub_link {other : BitVec 64} (bad : other ≠ k.target base) (got : ReadOK s (memory s) (k.cell base) 8 other)
    (link : (k.slot, k.dst) ∈ H.links) : ¬ FileData s base (H.tables base) := by
  intro file
  let c : Constant := ⟨k.slot, bytes8 (k.target base)⟩
  have hc : c ∈ H.tables base := List.mem_append_left _ (List.mem_map_of_mem link)
  have read := file.entry hc (k := 8) (n := 1) (i := 0) rfl (by decide) (V := memory s) (fun _ _ => rfl)
  rw [show c.word (8 * 0) 8 = k.target base from bytes8_word _ _, show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl, BitVec.add_zero] at read
  have eq : bytes8 other = bytes8 (k.target base) := by
    refine List.map_congr_left fun j hj => ?_
    have lt := List.mem_range.mp hj
    exact Option.some.inj ((got.bytes j lt).symm.trans (read.bytes j lt))
  exact bad (by simpa only [bytes8_word] using congrArg (fun bs => (⟨k.slot, bs⟩ : Constant).word 0 8) eq)

/-- WRONG CASE: our function has changed a byte of the slot before the call. -/
theorem not_stub_same {q : BitVec 64} (inside : bytes (k.cell base) 8 q) (changed : a.V q ≠ memory s q) :
    ¬ k.Untouched base s a.V := fun same => changed (same q inside)

/-- WRONG CASE: the named destination stands on a guarded page. -/
theorem not_stub_landing (named : k.dst ∈ H.lands) (guarded : el0FetchGuarded? (seeReset s) (k.target base) = some true) :
    ¬ H.landing base s := fun landing => by have e := guarded.symm.trans (landing _ named); contradiction
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
