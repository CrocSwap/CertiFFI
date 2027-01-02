/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.ThreadEnter.Code
import CertiFFI.Card.Tests.JointClaim.ThreadEnter.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.JointClaimThread
import CertiFFI.Card.Entry.CallSafety.MemoryValues
/-! `__thread int depth; int enter(void) { return ++depth; }`, see enter.c. `depth` stands 16 bytes behind the thread register, a number that the linker has fixed.
The function raises it by one and returns the new value, modulo 2^32. `errno` is named beside it: it stands elsewhere and keeps its value. -/

noncomputable section
namespace CertiFFI.Card.Tests.ThreadEnter
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Steps.enter
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

/-! ## The statement -/
/-- The variable of the thread: one number of 4 bytes, 16 bytes behind the thread register. -/
abbrev depth : Memory.Block := ⟨.thread 16, 4, 4, [⟨0, 4, 1, []⟩], .update, false, false⟩
abbrev header : Header := { code := fun _ => code, blocks := [depth], errno := true, free18 := true, kept := 18, answer := .bits 0 0 32 }
/-- `depth` before the call. -/
def old (m : header.Held) : BitVec 32 := (show Vector (BitVec 32) 1 from m.blocks.1.1)[0]
def holding (n e : BitVec 32) : header.Left := ⟨((#v[n], ()), ()), (), (), e, (), ()⟩
def value (_ : header.Seen) (m : header.Held) : End header := .returns ⟨old m + 1, (), holding (old m + 1) m.errno, []⟩
theorem header_sound : header.sound 0 = true := by decide +kernel

/-! ## The way -/
variable {s : State} {d : BitVec 32}
/-- The address in the thread register. -/
abbrev thread (s : State) : BitVec 64 := ArmFull.Register.TPIDR_EL0.get s.regs
/-- Behind the `mrs`. -/
abbrev begun (s : State) : StateSnap := ⟨(initial s).g.setIfInBounds 1 (thread s), (initial s).sp, (initial s).fl, (initial s).V⟩
/-- `add x1, x1, #0, lsl #12` changes nothing. -/
theorem regs1 : (path0.after1 image (begun s)).g = s.regs.gpr.setIfInBounds 1 (thread s) := by
  show (begun s).g.setIfInBounds 1 (KitL1.addSubImmU false (⟨1, 1, 1, 0, 1⟩ : AddSubImm.Fields) _).1 = _
  rw [KitL1.addSubImmU_val64 _ _ _ rfl]
  have zero : Sail.BitVec.zeroExtend (0#24) 64 = 0#64 := by decide
  simp [initial, KitL1.op64U, AddSubImm.immOf, snapRegs, zero]
theorem regs2 : (path0.after2 image (begun s)).g = s.regs.gpr.setIfInBounds 1 (thread s + 16) := by
  refine (congrArg (fun x => (path0.after1 image (begun s)).g.setIfInBounds 1 x) (Transfer.addImm (path0.after1 image (begun s)).g _ _ 1 1 16#12 (by decide))).trans ?_
  rw [regs1]
  simp
theorem regs4 : (path0.after4 image (begun s) d).g = (s.regs.gpr.setIfInBounds 1 (thread s + 16)).setIfInBounds 0 ((d + 1).setWidth 64) := by
  have g3 : (path0.after3 image (begun s) d).g = (s.regs.gpr.setIfInBounds 1 (thread s + 16)).setIfInBounds 0 (d.setWidth 64) := by
    show (path0.after2 image (begun s)).g.setIfInBounds 0 _ = _
    rw [regs2]; rfl
  have x0 : (path0.after3 image (begun s) d).g[0] = d.setWidth 64 := by rw [g3]; simp
  refine (congrArg (fun x => (path0.after3 image (begun s) d).g.setIfInBounds 0 x) (addImmW (path0.after3 image (begun s) d).g _ _ 0 0 1#12 (by decide) x0)).trans ?_
  rw [g3]
  simp
theorem place3 : baseOf (path0.after2 image (begun s)).g (path0.after2 image (begun s)).sp 1 + BitVec.ofInt 64 0 = depth.base s + BitVec.ofNat 64 0 := by
  show (path0.after2 image (begun s)).g[1] + _ = (thread s + BitVec.ofNat 64 16) + _
  rw [regs2]; simp
theorem place5 : baseOf (path0.after4 image (begun s) d).g (path0.after4 image (begun s) d).sp 1 + BitVec.ofInt 64 0 = depth.base s + BitVec.ofNat 64 0 := by
  show (path0.after4 image (begun s) d).g[1] + _ = (thread s + BitVec.ofNat 64 16) + _
  rw [regs4]; simp
theorem stored : Sail.BitVec.castWidth (m := 4 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 32 0 (KitL1.onGpr (path0.after4 image (begun s) d).g)) = d + 1 := by
  rw [KitLoad.castWidth_same]
  exact (read_w (path0.after4 image (begun s) d).g 0 (by decide) (v := (d + 1).setWidth 64) (by rw [regs4]; simp)).trans ((low32 _).trans (narrow32 _))

/-! ## The whole function -/
/-- The number in `errno`, for the bookkeeping: a store into `depth` leaves it alone. -/
def errnoPiece (own : Own) (e : BitVec 32) : Obj := ⟨⟨true, own.errno, 4⟩, fun V => Versions.wordView V own.errno 4 e, fun same h j hj => (same j hj).trans (h j hj)⟩

theorem works : WorksJoint header () 0 (fun _ _ => True) (fun _ _ => 0) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded image plan E := l
  obtain ⟨_, _, _, ⟨_, _, _, _, _, blocks, _, _, _, errno, _, readable⟩, _, _, apart, _⟩ := prem
  have given : BlockGiven depth E s m.blocks.1 := blocks.1
  have errno : ErrnoGiven own [] E s true m.errno := errno
  have free := (show _ ∧ _ from readable).2
  have inside : Inside depth.size depth.parts := by decide
  have small : ∀ a ∈ header.allAreas 0 s hid 0 m ++ header.errnoArea own, a.size = 0 ∨ a.start.toNat + a.size ≤ 2^55 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inl rfl
    rcases List.mem_cons.mp ha with rfl | ha
    · exact .inr given.low
    · obtain rfl := List.mem_singleton.mp ha
      exact .inr errno.2.1
  have now : Now s (header.allAreas 0 s hid 0 m ++ header.errnoArea own) [stackObj s 0, blockObj s depth inside m.blocks.1, errnoPiece own m.errno] (memory s) :=
    ⟨rfl, apart, small, by
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · trivial
      rcases List.mem_cons.mp ho with rfl | ho
      · exact BlockHolds.start given (.inr rfl)
      · obtain rfl := List.mem_singleton.mp ho
        exact errno.2.2.2.2.2.2, fun _ _ => rfl⟩
  obtain ⟨span3, read3⟩ := now.loadField given (.inr rfl) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (al := 4) (off := 0) (n := 4) (d := old m) place3 (by decide) (by decide) (by decide)
    (fun h => h.1 0 (by decide))
  obtain ⟨span5, write5, after⟩ := now.storeField given rfl (i := 1) rfl (al := 4) (off := 0) (n := 4) (y' := (show Contents depth.parts from (#v[old m + 1], ()))) (place5 (d := old m)) (stored (s := s) (d := old m))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by
      refine ⟨fun i hi => .inr (.inl ?_), trivial⟩
      have : i = 0 := Nat.lt_one_iff.mp hi
      subst this
      refine ⟨by decide, by decide, ?_⟩
      show old m + 1 = BitVec.extractLsb' 0 32 (old m + 1)
      simp)
  have regs : (path0.out image (begun s) (old m)).g = _ := regs4 (s := s) (d := old m)
  have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out image (begun s) (old m)).g[j] = s.regs.gpr[j] := by
    intro j hj ge
    rw [regs]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  refine RestThread.ends_exit (fars := []) (lands := []) start (startSnap s) fun low link => ?_
  refine RestThread.read (single0.step (img := image) l good det s (initial s) free) (RestThread.last ?_)
  refine Rest.own (path0.body (img := image) l good det s _ (begun s) (old m) span3 read3 span5 write5) ?_
  refine Rest.finish good det (Layout.checkedRet l (i := 6) (by decide +kernel)) low link (kept 30 (by decide) (by decide)) fun t stop floats snap => ?_
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, (path0.out image (begun s) (old m)).g, (path0.out image (begun s) (old m)).V, rfl, snap, fun j hj ge _ => kept j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ⟨?_, trivial⟩, trivial, trivial, ?_, trivial, trivial⟩
  · show reg 32 (path0.out image (begun s) (old m)).g 0 = old m + 1
    rw [regs, reg_low _ 0 (by decide) (by decide), Vector.getElem_setIfInBounds_self]
    exact (low32 _).trans (narrow32 _)
  · exact fun q far => after.rest q fun a ha w => far a ha w
  · have h : BlockHolds s depth _ (show Contents depth.parts from (#v[old m + 1], ())) := after.holds _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact h.written (valid_free _ (by decide) _)
  · exact after.holds (errnoPiece own m.errno) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
end CertiFFI.Card.Tests.ThreadEnter
end
