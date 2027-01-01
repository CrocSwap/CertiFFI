/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointLentRules
import OpenDoor.length_of
import OpenDoor.length_of.Paths
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.MemoryValues
noncomputable section
namespace OpenDoor.length_of
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.length_of

/- The box holds first and count. `find` knows where the item with this key is: key and name, 16 bytes of it; and behind the pointer `name`, if it isn't 0, the 8 bytes of a length. -/
abbrev box : Block := ⟨.reg 0, 16, 8, [⟨0,8,1,[]⟩, ⟨8,8,1,[]⟩], .read, false, false⟩
abbrev finding : Described := { blocks := [box], inputs := [⟨1, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }
abbrev find : Assumption := { entry := .at_ 0x10000120, room := 0, calls := [0x100001bc], says := .described finding, lends := [{ at_ := .result, size := 16, align := 8 }, { at_ := .behind 0 8, size := 8, align := 8 }] }
abbrev header : Header := { code := fun _ => code, blocks := [box], inputs := [⟨1, 0, 64, []⟩], assumed := [find], listed := [0], free18 := true, kept := 18, answer := .bits 0 0 64 }

/-- Nothing is promised of the answer. -/
def model : finding.Model := fun _ _ out => out.fresh = []
def models : Models header.assumed := (model, ())

def answer (x : BitVec 64) : End header := .returns ⟨x, (), ⟨((), ()), (), (), (), (), ()⟩, []⟩
/-- THE MODEL. First `find` is asked, with this box and this key. Then the end. It answered 0: 0. Otherwise the pointer at byte 8 of the item that it lent: if that is 0, then 0; else the number where it leads. -/
def value (c : header.Seen) (m : header.Held) (e : End header) : Prop :=
  match c.replies with
  | [] => e = .asks ⟨0, show 0 < 1 by decide⟩ ([(c.x 1).toNat], (), ⟨(m.blocks.1, ()), (), (), (), (), (), ()⟩)
  | r :: _ => (r.x0 = 0#64 ∧ e = answer 0#64) ∨ (r.x0 ≠ 0#64 ∧ ∃ name, r.lent header 0 8 8 = some name ∧
      ((name = 0#64 ∧ e = answer 0#64) ∨ (name ≠ 0#64 ∧ ∃ length, r.lent header 1 0 8 = some length ∧ e = answer length)))

theorem sound : header.sound 16 = true := by decide +kernel

theorem fair : Says.Fair (.described finding) model := by
  refine ⟨nofun, fun _ _ _ => ⟨⟨⟨0#64, (), ⟨((), ()), (), (), (), (), ()⟩, []⟩, rfl⟩, fun _ _ => ⟨⟨nofun, trivial⟩, ⟨trivial, trivial⟩, trivial⟩⟩, ?_⟩
  intro c c' m m' _ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

abbrev input (z : Contents box.parts) : Held finding.blocks finding.arrays finding.vars finding.errno finding.coded := ⟨(z, ()), (), (), (), (), (), ()⟩

theorem owes {E : Env} {v : State} {own : Own} {z : Contents box.parts}
    (g : BlockGiven box E v z) : (find.contract model header.caller 0 own []).Owes 0 E v := by
  refine ⟨⟨fun w hw => by cases List.mem_singleton.mp hw; exact .inl rfl, nofun, input z, ⟨⟨g, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, ?_, nofun⟩, trivial⟩
  intro i j _ hj lt
  have : j < 2 := hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  exact .inr (.inl fun _ _ => Nat.zero_le _)

theorem changes {v : State} {own : Own} {h : History} (q : BitVec 64) :
    ¬ (find.contract model header.caller 0 own h).Changes v q := by
  rintro ((⟨no, _⟩ | ⟨_, _, _, a, ha, w, _⟩) | no)
  · cases no
  · cases List.mem_singleton.mp ha; cases w
  · exact no

/- Passing the box to find after saving x29 and x30. -/
theorem passBox {E : Env} {s v : State} {z : Contents box.parts}
    (src : BlockGiven box E s z) (walk : Walks (seeReset s) (seeReset v))
    (eq : box.base v = box.base s) (same : Versions.SameOn (memory s) (memory v) (box.base s) 16) :
    BlockGiven box E v z := by
  refine ⟨by rw [eq]; exact src.some, by rw [eq]; exact src.low, by rw [eq]; exact src.aligned, ?_, fun no => (no rfl).elim⟩
  intro _
  rw [eq]
  obtain ⟨rd, view, valid⟩ := src.read (.inl rfl)
  refine ⟨⟨⟨rd.low, fun j hj => walk.normal (rd.normal j hj)⟩, ?_⟩, Holds.carry same _ _ (by decide) view, valid⟩
  intro j hj
  exact (congrArg Option.isSome (same j hj)).trans (rd.present j hj)

theorem apartAt {as_ : List Area} (sep : ApartAll [] as_) (i j : Nat)
    (hi : i < as_.length) (hj : j < as_.length) (lt : i < j) (w : as_[i].written = true) :
    Versions.Apart as_[i].start as_[i].size as_[j].start as_[j].size := by
  rcases sep i j hi hj lt with h | h | h | h
  · exact absurd (w.symm.trans h.1) (by decide)
  · exact h
  · cases h.1
  · cases h

theorem zeroed (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) g = 0#64 := by
  change KitL1.moveWideG .MoveWideOp_Z (⟨1, 0, 0, 0⟩ : MoveWide.Fields) (Vector.replicate 31 0) = 0#64
  decide +kernel
/-- The item. -/
abbrev at_ (d : State) : BitVec 64 := d.regs.gpr[0] + BitVec.ofNat 64 0 - BitVec.ofNat 64 0
/-- What the statement says of the end, for the one call that was made: in `v`, back in `d`. -/
theorem told_none {s v d : State} {own : Own} {m : header.Held} (zero : d.regs.gpr[0] = 0#64) : value (header.seen s (header.replies own [⟨0, v, d, .none⟩])) m (answer 0#64) := .inl ⟨zero, rfl⟩
theorem bytes_of {d : State} {name : BitVec 64} (some_ : d.regs.gpr[0] ≠ 0#64) (view : Versions.wordView (memory d) (at_ d + BitVec.ofNat 64 8) 8 name) :
    find.lentBytes d = [(List.range 16).map fun i => memory d (at_ d + BitVec.ofNat 64 i), if name = 0 then [] else (List.range 8).map fun i => memory d (name + BitVec.ofNat 64 i)] := by
  have n : number (memory d) (at_ d + BitVec.ofNat 64 8) 8 = name := number_of_view view
  have b := Assumption.lentBytes_two (a := find) (plus := 0) (minus := 0) (size := 16) (align := 8) (o := 8) (size' := 8) (align' := 8) rfl d some_
  simp only at b
  rw [show number (memory d) (arg 64 d 0 + BitVec.ofNat 64 0 - BitVec.ofNat 64 0 + BitVec.ofNat 64 8) 8 = name from n] at b
  exact b
theorem named {v d : State} {own : Own} {name : BitVec 64} (some_ : d.regs.gpr[0] ≠ 0#64) (view : Versions.wordView (memory d) (at_ d + BitVec.ofNat 64 8) 8 name) :
    Reply.lent (⟨0, d.regs.gpr[0], d.regs.gpr[1], lane d 0 64, errnoIn header.errno own d, Dealt.none, leftBy header.assumed ⟨0, v, d, .none⟩⟩ : Reply) header 0 8 8 = some name := by
  refine Reply.word_at (size := 16) (V := memory d) (p := at_ d) ?_ (by decide) view
  show (find.lentBytes d)[0]? = _
  rw [bytes_of some_ view]; rfl
theorem told_bare {s v d : State} {own : Own} {m : header.Held} (some_ : d.regs.gpr[0] ≠ 0#64) (view : Versions.wordView (memory d) (at_ d + BitVec.ofNat 64 8) 8 0#64) :
    value (header.seen s (header.replies own [⟨0, v, d, .none⟩])) m (answer 0#64) := .inr ⟨some_, _, named some_ view, .inl ⟨rfl, rfl⟩⟩
theorem told_some {s v d : State} {own : Own} {m : header.Held} {name length : BitVec 64} (some_ : d.regs.gpr[0] ≠ 0#64) (view : Versions.wordView (memory d) (at_ d + BitVec.ofNat 64 8) 8 name) (has : name ≠ 0#64)
    (word : Versions.wordView (memory d) (name + BitVec.ofNat 64 0) 8 length) : value (header.seen s (header.replies own [⟨0, v, d, .none⟩])) m (answer length) := by
  refine .inr ⟨some_, name, named some_ view, .inr ⟨has, length, ?_, rfl⟩⟩
  refine Reply.word_at (size := 8) (V := memory d) (p := name) ?_ (by decide) word
  show (find.lentBytes d)[1]? = _
  rw [bytes_of some_ view]; exact congrArg some (ite_eq_right has)

theorem works : WorksJoint header models 0 (fun _ _ => True) (fun _ _ => 16) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume1, _⟩, _, ⟨_, _, _, _, _, blocks, _⟩, _, lent, apart, _⟩ := prem
  have src : BlockGiven box E s m.blocks.1 := blocks.1
  have sep : ApartAll [] [⟨true, below s 16, 16⟩, ⟨false, box.base s, 16⟩] := apart
  have clearBox : Versions.Apart (below s 16) 16 (box.base s) 16 := apartAt sep 0 1 (by simp) (by simp) (by decide) rfl
  have stack : StackGiven (16 + 0) E s := lent (show (16 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  have stackArea : (⟨true, below s 16, 16⟩ : Area) ∈ header.allAreas 0 s hid 16 m := List.mem_cons_self ..
  have wide : ∀ {h : History} {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (header.scopeAll (header.allAreas 0 s hid 16 m ++ header.errnoArea own) hs h) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => .inl ⟨_, List.mem_append_left _ stackArea, Library.frame_stack (F := 16) (room := 0) (h.covers i hi)⟩⟩
  refine LentRest.ends (far := Assumption.far 0 own s find) (more := []) start (startSnap s) fun low link => ?_
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc1 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  -- stp x29, x30, [sp, #-16]!; mov x29, sp
  refine LentRest.own (path0.body (img := image) l good det s _ (initial s) (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
  let a : StateSnap := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
  have spA : a.sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc1
  have slot29 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill a.V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view : a.V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) a.V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
    rw [view]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
  have far := Library.outside_frame (room := 0) mem
  have found : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x10000120) (0 + BitVec.ofNat 64 0x100001bc) s a v →
      BlockGiven box E v m.blocks.1 := fun v ent =>
    passBox src ent.regs.walks ((ent.regs.regs 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide)))
      fun j hj => (ent.snap.2.2.2.2 _ (Library.untagged_at src.low hj)).trans (mem.keep clearBox j hj)
  -- bl find
  have at3 : site image 2 = 0 + BitVec.ofNat 64 0x100001bc := by decide +kernel
  have at4 : 0 + BitVec.ofNat 64 0x100001bc + 4#64 = site image 3 := by decide +kernel
  have start_ : (0 + BitVec.ofNat 64 0x10000120 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨there, _, holds1⟩ := assume1.holds start_
  have old1 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000120]) (target := 0 + BitVec.ofNat 64 0x10000120) (i := 2) l good (by decide +kernel) there (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 2 = 0 + BitVec.ofNat 64 0x100001bc from at3] at old1
  rw [at3]
  refine LentRest.call (k := 0) (c := find.contract model header.caller 0 own []) (signs := false) (own := own) (distance := 0x10000120)
    (Also := fun v d => ∀ b ∈ find.lent d, LentWell own [⟨0, v, d, .none⟩] (header.writes own (header.allAreas 0 s hid 16 m ++ header.errnoArea own) hs [⟨0, v, d, .none⟩]) d b) good det
    (fun v came due pay => ⟨(holds1 .call 0x100001bc (List.mem_singleton.mpr rfl) [] v came due pay nofun).1, fun d r ret b mem => by
      obtain rfl : r = Dealt.none := ret.2
      exact assume1.well (how := .call) (d := 0x100001bc) start_ (List.mem_singleton.mpr rfl) came due pay nofun ret mem⟩)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old1.row, old1.resume, old1.stack, old1.below, old1.level⟩
    (fun v ent => owes (found v ent)) ?_
  intro v1 d1 w1 ent1 _ well1 home same1 plain1 behind1
  rw [at4]
  have clear : ∀ {v h} (q : BitVec 64), (find.contract model header.caller 0 own h).Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q c => (changes q c).elim
  have asked : header.Follows 0 own E value s m [⟨0, v1, d1, .none⟩] := by
    refine ⟨trivial, fun _ => ⟨⟨0, by decide⟩, _, rfl, rfl, ?_, rfl, input m.blocks.1, ⟨⟨found v1 ent1, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, ⟨rfl, trivial⟩, trivial, rfl, rfl, rfl⟩⟩
    have key : v1.regs.gpr[1] = s.regs.gpr[1] := (ent1.regs.regs 1 (by decide) (by decide)).trans (regsA 1 (by decide) (by decide))
    show [(Claim.reg 64 s.regs.gpr 1).toNat] = [((Claim.reg 64 v1.regs.gpr 1).extractLsb' 0 64).toNat]
    have same : Claim.reg 64 v1.regs.gpr 1 = Claim.reg 64 s.regs.gpr 1 := by simp [Claim.reg, key]
    rw [same]; simp
  have back29 := behind1.slot spA small clear (by decide) slot29
  have back30 := behind1.slot spA small clear (by decide) slot30
  have grant1 := grant.carry home
  have spW : w1.sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (behind1.sp.trans spA).trans (BitVec.add_zero _).symm
  have acc5 := FrameSlots.grantAt grant1 0 16 8 (by decide) (by decide) (by decide) spW
  -- ldp x29, x30, [sp], #16 has run; ret
  have rest : ∀ (i : Nat) (x : BitVec 64) (o : StateSnap), (i = 8 ∨ i = 11) → o.g = ((w1.g.setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] → o.sp = s.regs.SP_EL0 → o.fl = none → o.V = w1.V →
      value (header.seen s (header.replies own [⟨0, v1, d1, .none⟩])) m (answer x) →
      LentRest plan E (header.scopeAll (header.allAreas 0 s hid 16 m ++ header.errnoArea own) hs) [Assumption.far 0 own s find]
        (fun h t => (true = true → header.Follows 0 own E value s m h) ∧ ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
          header.Holds 0 s own m 16 (header.allAreas 0 s hid 16 m ++ header.errnoArea own) hs h t e) s d1 [⟨0, v1, d1, .none⟩] (site image i) o := by
    intro i x o ends og osp ofl oV val
    refine LentRest.finish good det (Layout.checkedRet l (i := i) (by rcases ends with rfl | rfl <;> decide +kernel)) low link (by rw [og]; simp) fun t stop floats walk snap => ?_
    refine ⟨fun _ => asked, _, val, fun _ => ⟨stop, floats⟩, _, _, rfl, ⟨walk, snap.2.1, snap.2.2.1.trans osp, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ⟨.inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
    · intro j hj ge ne18
      have ge : (18 : Nat) ≤ j := ge
      have ge' : 19 ≤ j := by omega
      rw [og]
      by_cases e30 : j = 30
      · subst e30; simp
      by_cases e29 : j = 29
      · subst e29; simp
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact (behind1.saved j hj ge' e30).trans (regsA j hj e29)
    · show reg 64 _ 0 = x
      rw [og, reg_low _ 0 (by decide) (by decide)]
      rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
      simp
    · intro q none
      have noS : ¬ Library.Stack 16 s q := fun h => none _ (List.mem_append_left _ stackArea) rfl h
      rw [oV]
      exact (behind1.same q (changes q) fun h => noS (Library.lent_in (F := 16) spA h)).trans (far q noS)
  have put : ∀ {x y : BitVec 64}, x = y → ((w1.g.setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] = ((w1.g.setIfInBounds 0 y).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := fun h => by rw [h]
  have over : ∀ (x y : BitVec 64), (w1.g.setIfInBounds 0 x).setIfInBounds 0 y = w1.g.setIfInBounds 0 y := fun x y => by
    apply Vector.ext; intro j hj; by_cases e : j = 0
    · subst e; simp
    · simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have spEnd := (FrameSlots.move spW (by decide +kernel : BitVec.ofNat 64 0 + BitVec.ofInt 64 16 = BitVec.ofNat 64 16)).trans (FrameSlots.top _ _).symm
  by_cases zero : d1.regs.gpr[0] = 0#64
  · -- cbz x0: find answered NULL
    refine LentRest.own (path1.body (img := image) l good det d1 _ w1 s.regs.gpr[29] s.regs.gpr[30]
      ((CompareValue.cbzX w1.g 0 (by decide) rfl).trans (decide_eq_true (by rw [same1]; exact zero)))
      (wide acc5.1) (FrameSlots.aligned grant1 0 (by decide) spW) (FrameSlots.readPair grant1 (by decide) spW back29 back30)) ?_
    exact rest 11 0#64 _ (.inr rfl) (put (zeroed w1.g)) spEnd rfl rfl (told_none zero)
  · -- ldr x0, [x0, #8]: the pointer in the item
    have all := Assumption.lent_two (a := find) (plus := 0) (minus := 0) (size := 16) (align := 8) (o := 8) (size' := 8) (align' := 8) rfl d1 zero
    simp only at all
    have item_ : (at_ d1, 16, 8) ∈ find.lent d1 := by rw [all]; exact List.mem_cons_self ..
    have well := well1 _ item_
    have near := Header.lent_now (H := header) (a := find) (c := ⟨0, v1, d1, .none⟩) (h := []) rfl item_
    obtain ⟨name, word, load⟩ := well.load (V := w1.V) plain1 8 8 (show 8 + 8 ≤ 16 by decide)
    have loc : baseOf (path2.after3 image w1).g (path2.after3 image w1).sp 0 + BitVec.ofInt 64 8 = at_ d1 + BitVec.ofNat 64 8 := by
      show w1.g[0] + _ = _
      rw [same1]; simp [at_]
    have some3 : cbzIsZero 1 0 w1.g = false := (CompareValue.cbzX w1.g 0 (by decide) rfl).trans (decide_eq_false (by rw [same1]; exact zero))
    have val4 : (path2.after4 image w1 name).g = w1.g.setIfInBounds 0 name := congrArg (fun x => w1.g.setIfInBounds 0 x) (Transfer.loadX name)
    have first : (path2.after4 image w1 name).g[0] = name := by simp [val4]
    by_cases bare : name = 0#64
    · -- cbz x0: no name
      refine LentRest.own (path2.body (img := image) l good det d1 _ w1 name s.regs.gpr[29] s.regs.gpr[30] some3
        (by rw [loc]; exact well.span near (show 8 + 8 ≤ 16 by decide) (show 8 ∣ 8 by decide) (by decide)) (by rw [loc]; exact load)
        ((CompareValue.cbzX _ 0 (by decide) rfl).trans (decide_eq_true (first.trans bare)))
        (wide acc5.1) (FrameSlots.aligned grant1 0 (by decide) spW) (FrameSlots.readPair grant1 (by decide) spW back29 back30)) ?_
      refine rest 11 0#64 _ (.inr rfl) ?_ spEnd rfl rfl (told_bare zero (bare ▸ word))
      show (((path2.after4 image w1 name).g.setIfInBounds 0 _).setIfInBounds 29 _).setIfInBounds 30 _ = _
      rw [val4, over]; exact put (zeroed _)
    · -- ldr x0, [x0]: what the pointer leads to
      have q : number (memory d1) (at_ d1 + BitVec.ofNat 64 8) 8 = name := number_of_view word
      have name_ : (name, 8, 8) ∈ find.lent d1 := by
        rw [all, show number (memory d1) (arg 64 d1 0 + BitVec.ofNat 64 0 - BitVec.ofNat 64 0 + BitVec.ofNat 64 8) 8 = name from q, ite_eq_right (show ¬ name = 0 from bare)]; simp
      have well2 := well1 _ name_
      have near2 := Header.lent_now (H := header) (a := find) (c := ⟨0, v1, d1, .none⟩) (h := []) rfl name_
      obtain ⟨length, word2, load2⟩ := well2.load (V := w1.V) plain1 0 8 (show 0 + 8 ≤ 8 by decide)
      have loc2 : baseOf (path3.after5 image w1 name).g (path3.after5 image w1 name).sp 0 + BitVec.ofInt 64 0 = name + BitVec.ofNat 64 0 := congrArg (fun x => x + BitVec.ofNat 64 0) first
      refine LentRest.own (path3.body (img := image) l good det d1 _ w1 name length s.regs.gpr[29] s.regs.gpr[30] some3
        (by rw [show baseOf (path3.after3 image w1).g (path3.after3 image w1).sp 0 + BitVec.ofInt 64 8 = at_ d1 + BitVec.ofNat 64 8 from loc]; exact well.span near (show 8 + 8 ≤ 16 by decide) (show 8 ∣ 8 by decide) (by decide))
        (by rw [show baseOf (path3.after3 image w1).g (path3.after3 image w1).sp 0 + BitVec.ofInt 64 8 = at_ d1 + BitVec.ofNat 64 8 from loc]; exact load)
        ((CompareValue.cbzX _ 0 (by decide) rfl).trans (decide_eq_false fun z => bare (first.symm.trans z)))
        (by rw [loc2]; exact well2.span near2 (show 0 + 8 ≤ 8 by decide) (show 8 ∣ 8 by decide) (by decide)) (by rw [loc2]; exact load2)
        (wide acc5.1) (FrameSlots.aligned grant1 0 (by decide) spW) (FrameSlots.readPair grant1 (by decide) spW back29 back30)) ?_
      refine rest 8 length _ (.inl rfl) ?_ spEnd rfl rfl (told_some zero word bare word2)
      show (((path2.after4 image w1 name).g.setIfInBounds 0 _).setIfInBounds 29 _).setIfInBounds 30 _ = _
      rw [val4, over]; exact put (Transfer.loadX length)
#print axioms works
end OpenDoor.length_of
end
