/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.ThreadNoted.Code
import CertiFFI.Card.Tests.JointClaim.ThreadNoted.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.JointClaimThread
import CertiFFI.Card.Entry.CallSafety.MemoryValues
/-! `__thread int depth; int noted(void) { note(); return ++depth; }`. `note` is only assumed: it returns and changes nothing that the statement names.
The function reads the thread register behind the call. So the statement assumes that `note` keeps it (`threadKept`). -/
noncomputable section
namespace CertiFFI.Card.Tests.ThreadNoted
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open Steps.noted
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-! ## The statement -/
abbrev depth : Memory.Block := ⟨.thread 16, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩
/-- `void note(void)`: takes nothing, tells nothing, changes nothing that the statement names. -/
def says : Described := { answer := .void, allowed := fun _ _ => True }
def silence : Gives says.answer says.float says.blocks says.arrays says.vars says.errno := ⟨(), (), ⟨(), (), (), (), (), ()⟩, []⟩
def model : says.Model := exactly fun _ _ => silence
/-- 512 bytes of stack are the author's number. -/
def note : Assumption := { entry := .at_ 0x4001c0, room := 512, calls := [0x400158], says := .described says }
abbrev header : Header := { code := fun _ => code, assumed := [note], blocks := [depth], threadKept := true, free18 := true, kept := 18, answer := .bits 0 0 32 }
def models : Models header.assumed := (model, ())
def old (m : header.Held) : BitVec 32 := (show Vector (BitVec 32) 1 from m.blocks.1.1)[0]
def holding (n : BitVec 32) : header.Left := ⟨((#v[n], ()), ()), (), (), (), (), ()⟩
def value (_ : header.Seen) (m : header.Held) : End header := .returns ⟨old m + 1, (), holding (old m + 1), []⟩
theorem header_sound : header.sound 528 = true := by decide +kernel
theorem fair : Says.Fair (.described says) model :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ => ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-! ## The assumed function -/
abbrev promise (own : Own) (h : History) := note.contract model header.caller 0 own h
theorem finds {E : Env} {v : State} {own : Own} {h : History} : says.Finds 0 own h E v ⟨(), (), (), (), (), (), ()⟩ := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem owes {E : Env} {v : State} {own : Own} {h : History} : (promise own h).Owes 512 E v := by
  refine ⟨⟨nofun, nofun, _, finds, ?_, nofun⟩, trivial⟩
  intro i j _ hj lt
  have : j < 1 := hj
  omega
theorem changes {v : State} {own : Own} {h : History} (q : BitVec 64) : ¬ (promise own h).Changes v q := by
  rintro ((⟨no, _⟩ | ⟨_, _, _, a, ha, _⟩) | no)
  · cases no
  · cases ha
  · exact no
/-- What `threadKept` in the header assumes of `note`. -/
theorem kept {v d : State} {own : Own} {h : History} (g : (promise own h).Gives v d) : ThreadSame v d := g.2.2.2

/-! ## Behind the `mrs` -/
variable {s : State} {w : StateSnap} {d : BitVec 32}
/-- The address in the thread register. -/
abbrev thread (s : State) : BitVec 64 := ArmFull.Register.TPIDR_EL0.get s.regs
abbrev begun (s : State) (w : StateSnap) : StateSnap := ⟨w.g.setIfInBounds 1 (thread s), w.sp, w.fl, w.V⟩
theorem regs4 : (path1.after4 image (begun s w)).g = w.g.setIfInBounds 1 (thread s) := by
  show (begun s w).g.setIfInBounds 1 (KitL1.addSubImmU false (⟨1, 1, 1, 0, 1⟩ : AddSubImm.Fields) _).1 = _
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]
  have zero : Sail.BitVec.zeroExtend (0#24) 64 = 0#64 := by decide
  simp [KitL1.op64U, AddSubImm.immOf, snapRegs, zero]
theorem regs5 : (path1.after5 image (begun s w)).g = w.g.setIfInBounds 1 (thread s + 16) := by
  refine (congrArg (fun x => (path1.after4 image (begun s w)).g.setIfInBounds 1 x) (Transfer.addImm (path1.after4 image (begun s w)).g _ _ 1 1 16#12 (by decide))).trans ?_
  rw [regs4]
  simp
theorem regs7 : (path1.after7 image (begun s w) d).g = (w.g.setIfInBounds 1 (thread s + 16)).setIfInBounds 0 ((d + 1).setWidth 64) := by
  have g6 : (path1.after6 image (begun s w) d).g = (w.g.setIfInBounds 1 (thread s + 16)).setIfInBounds 0 (d.setWidth 64) := by
    show (path1.after5 image (begun s w)).g.setIfInBounds 0 _ = _
    rw [regs5]; rfl
  have x0 : (path1.after6 image (begun s w) d).g[0] = d.setWidth 64 := by rw [g6]; simp
  refine (congrArg (fun x => (path1.after6 image (begun s w) d).g.setIfInBounds 0 x) (addImmW (path1.after6 image (begun s w) d).g _ _ 0 0 1#12 (by decide) x0)).trans ?_
  rw [g6]
  simp
theorem place6 : baseOf (path1.after5 image (begun s w)).g (path1.after5 image (begun s w)).sp 1 + BitVec.ofInt 64 0 = depth.base s + BitVec.ofNat 64 0 := by
  show (path1.after5 image (begun s w)).g[1] + _ = (thread s + BitVec.ofNat 64 16) + _
  rw [regs5]; simp
theorem place8 : baseOf (path1.after7 image (begun s w) d).g (path1.after7 image (begun s w) d).sp 1 + BitVec.ofInt 64 0 = depth.base s + BitVec.ofNat 64 0 := by
  show (path1.after7 image (begun s w) d).g[1] + _ = (thread s + BitVec.ofNat 64 16) + _
  rw [regs7]; simp
theorem stored : Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (KitL1.onGpr (path1.after7 image (begun s w) d).g)) = d + 1 := by
  rw [KitLoad.castWidth_same]
  exact (read_w (path1.after7 image (begun s w) d).g 0 (by decide) (v := (d + 1).setWidth 64) (by rw [regs7]; simp)).trans ((low32 _).trans (narrow32 _))

/-! ## Memory -/
abbrev frame (s : State) : BitVec 64 := s.regs.SP_EL0 - BitVec.ofNat 64 16
theorem slot_at (s : State) (k i : Nat) : frame s + BitVec.ofNat 64 k + BitVec.ofNat 64 i = below s 528 + BitVec.ofNat 64 (512 + k + i) := by
  show s.regs.SP_EL0 - BitVec.ofNat 64 16 + _ + _ = s.regs.SP_EL0 - BitVec.ofNat 64 528 + _
  rw [show (528 : Nat) = 16 + 512 from rfl, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
  have e : ∀ a b c d f : BitVec 64, a - b + d + f = a - (b + c) + (c + d + f) := by
    intro a b c d f
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    have n : -c + c = 0#64 := by rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
    calc a + -b + d + f = a + -b + 0#64 + d + f := by rw [BitVec.add_zero]
      _ = a + -b + (-c + c) + d + f := by rw [n]
      _ = _ := by ac_rfl
  exact e _ _ _ _ _
/-- The stack, with x29 and x30 of the caller in the frame. -/
def saved (s : State) : Obj := ⟨⟨true, below s 528, 528⟩, fun V => Saved.Spill V (frame s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] ∧ Saved.Spill V (frame s + BitVec.ofNat 64 8) 8 s.regs.gpr[30],
  fun same h => ⟨h.1.carry fun i hi => by rw [slot_at]; exact same _ (show 512 + 0 + i < 528 by omega), h.2.carry fun i hi => by rw [slot_at]; exact same _ (show 512 + 8 + i < 528 by omega)⟩⟩
/-- Only bytes of the stack have changed. -/
theorem overStack {T : List Area} {o o' b : Obj} {V U : CertiFFI.Card.Walk.Bytes} (now : Now s T [o, b] V) (at_ : o.area = ⟨true, below s 528, 528⟩) (same : o'.area = o.area)
    (far : ∀ q, ¬ Library.Stack 528 s q → U q = V q) (new : o'.holds U) : Now s T [o', b] U := by
  refine now.store (i := 0) rfl same (by rw [at_]) (off := 0) (n := 528) (by rw [at_]; exact Nat.le_of_eq (Nat.zero_add _)) ?_ new
  rw [at_]
  intro q lt
  refine far q ?_
  rintro ⟨j, hj, rfl⟩
  have e : (s.regs.SP_EL0 - BitVec.ofNat 64 528 + BitVec.ofNat 64 j - (below s 528 + BitVec.ofNat 64 0)).toNat = j := by
    show (s.regs.SP_EL0 - BitVec.ofNat 64 528 + BitVec.ofNat 64 j - (s.regs.SP_EL0 - BitVec.ofNat 64 528 + 0#64)).toNat = j
    rw [BitVec.add_zero, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have lt : 528 ≤ _ := lt
  rw [e] at lt
  omega

/-! ## The whole function -/
theorem works : WorksJoint header models 0 (fun _ _ => True) (fun _ _ => 528) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume1, _⟩, _, ⟨_, _, _, _, _, blocks, _, _, _, _, _, readable⟩, _, lent, apart, _⟩ := prem
  have given : BlockGiven depth E s m.blocks.1 := blocks.1
  have free := (show _ ∧ _ from readable).2
  have inside : Inside depth.size depth.parts := by decide
  have stack : StackGiven (16 + 512) E s := lent (show (528 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  let T : List Area := header.allAreas 0 s hid 528 m ++ header.errnoArea own
  have stackArea : (⟨true, below s 528, 528⟩ : Area) ∈ T := List.mem_cons_self ..
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (frame s) 16) p n a → CertiFFI.Card.Interrupt.SpanAt (InAreas T) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, stackArea, Library.frame_stack (F := 16) (room := 512) (h.covers i hi)⟩⟩
  have low : ∀ a ∈ T, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · refine .inr ?_
      show (s.regs.SP_EL0 - BitVec.ofNat 64 528).toNat + 528 ≤ 2^55
      have h1 := stack.room
      have h2 := stack.low
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h1)]
      have : (BitVec.ofNat 64 528).toNat = 528 := by decide
      omega
    · obtain rfl := List.mem_singleton.mp ha
      exact .inr given.low
  have now0 : Now s T [stackObj s 528, blockObj s depth inside m.blocks.1] (memory s) :=
    ⟨rfl, apart, low, by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      · obtain rfl := List.mem_singleton.mp ho
        exact BlockHolds.start given (.inr rfl), fun _ _ => rfl⟩
  refine RestThread.ends (far := Assumption.far 0 own s note) (more := []) start (startSnap s) fun low55 link => ?_
  have sp0 : (initial s).sp = frame s + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc1 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = frame s + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  -- stp x29, x30, [sp, #-16]!; mov x29, sp
  refine RestThread.own (path0.body (img := image) l good det s _ (initial s) (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
  let a : StateSnap := path0.out image (initial s)
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by omega)]
  have spA : a.sp = frame s := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) (Versions.storeReg (initial s).g 29 (by decide)) (Versions.storeReg (initial s).g 30 (by decide)) loc1
  have slot29 : Saved.Spill a.V (frame s + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill a.V (frame s + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view : a.V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) a.V (frame s) 16 := by
    rw [view]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
  have now1 : Now s T [saved s, blockObj s depth inside m.blocks.1] a.V := overStack now0 rfl rfl (Library.outside_frame (room := 512) mem) ⟨slot29, slot30⟩
  -- bl note
  have at2 : site image 2 = 0 + BitVec.ofNat 64 0x400158 := by decide +kernel
  have at3 : 0 + BitVec.ofNat 64 0x400158 + 4#64 = site image 3 := by decide +kernel
  obtain ⟨there, _, assume1⟩ := assume1 (show (0 + BitVec.ofNat 64 0x4001c0 : BitVec 64) ≠ 0#64 by decide)
  have old1 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x4001c0]) (target := 0 + BitVec.ofNat 64 0x4001c0) (i := 2) l good (by decide +kernel) there (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 2 = 0 + BitVec.ofNat 64 0x400158 from at2] at old1
  rw [at2]
  refine RestThread.call (k := 0) (c := promise own []) (signs := false) (own := own) (distance := 0x4001c0) good det
    (fun v came due pay => (assume1 .call 0x400158 (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old1.row, old1.resume, old1.stack, old1.below, old1.level⟩
    (fun _ _ => owes) (fun _ _ g => kept g) ?_
  intro v1 d1 w1 _ _ _ _ behind1
  rw [at3]
  have clear : ∀ {v h} (q : BitVec 64), (promise own h).Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q c => (changes q c).elim
  have now2 : Now s T [saved s, blockObj s depth inside m.blocks.1] w1.V := overStack now1 rfl rfl
    (fun q no => behind1.same q (changes q) fun h => no (Library.lent_in (F := 16) spA h))
    ⟨behind1.slot spA small clear (by decide) slot29, behind1.slot spA small clear (by decide) slot30⟩
  -- mrs x1, tpidr_el0
  refine RestThread.read (single3.step (img := image) l good det s w1 free) ?_
  refine RestThread.last ?_
  -- depth, and back
  obtain ⟨span6, read6⟩ := now2.loadField given (.inr rfl) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (al := 4) (off := 0) (n := 4) (d := old m) (place6 (w := w1)) (by decide) (by decide) (by decide)
    (fun h => h.1 0 (by decide))
  obtain ⟨span8, write8, now3⟩ := now2.storeField given rfl (i := 1) rfl (al := 4) (off := 0) (n := 4) (y' := (show Contents depth.parts from (#v[old m + 1], ()))) (place8 (w := w1) (d := old m)) (stored (s := s) (w := w1) (d := old m))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      refine ⟨fun i hi => .inr (.inl ?_), trivial⟩
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst this
      refine ⟨by decide, by decide, ?_⟩
      show old m + 1 = BitVec.extractLsb' 0 32 (old m + 1)
      simp)
  have slots := now3.holds (saved s) (List.mem_cons_self ..)
  have sp9 : (path1.after8 image (begun s w1) (old m)).sp = frame s + BitVec.ofNat 64 0 := (behind1.sp.trans spA).trans (BitVec.add_zero _).symm
  have acc9 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp9
  refine Rest.own (path1.body (img := image) l good det s _ (begun s w1) (old m) s.regs.gpr[29] s.regs.gpr[30] span6 read6 span8 write8
    (wide acc9.1) (FrameSlots.aligned grant 0 (by decide) sp9) (FrameSlots.readPair grant (by decide) sp9 slots.1 slots.2)) ?_
  have val : (path1.out image (begun s w1) (old m) s.regs.gpr[29] s.regs.gpr[30]).g =
      (((w1.g.setIfInBounds 1 (thread s + 16)).setIfInBounds 0 ((old m + 1).setWidth 64)).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30] := by
    show ((path1.after7 image (begun s w1) (old m)).g.setIfInBounds 29 _).setIfInBounds 30 _ = _
    rw [regs7]
  have spEnd : (path1.out image (begun s w1) (old m) s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp9 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 10) (by decide +kernel)) low55 link (by rw [val]; simp) fun t stop floats snap => ?_
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, _, _, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ⟨?_, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne18
    have ge : (18 : Nat) ≤ j := ge
    have ge' : 19 ≤ j := by omega
    rw [val]
    by_cases e30 : j = 30
    · subst e30; simp
    by_cases e29 : j = 29
    · subst e29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (behind1.saved j hj ge' e30).trans (regsA j hj e29)
  · show reg 32 _ 0 = old m + 1
    rw [val, reg_low _ 0 (by decide) (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self]
    exact (low32 _).trans (narrow32 _)
  · exact fun q far => now3.rest q fun a ha w => far a ha w
  · have h : BlockHolds s depth _ (show Contents depth.parts from (#v[old m + 1], ())) := now3.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact h.written (valid_free _ (by decide) _)
end CertiFFI.Card.Tests.ThreadNoted
end
