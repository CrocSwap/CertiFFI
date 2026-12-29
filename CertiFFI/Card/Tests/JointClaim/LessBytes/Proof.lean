/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Tests.JointClaim.LessBytes.Code
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Tests.JointClaim.LessBytes.Paths
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.CompareValue
/-! Our own example: `int less_bytes(const void *a, const void *b, size_t n) { return memcmp(a, b, n) < 0; }`. CONDITIONAL on `memcmp`: assumed, not proved. -/
noncomputable section
namespace CertiFFI.Card.Tests.LessBytes
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Library (Behind)
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
set_option autoImplicit false

/-- The address in the 0x4008b8. 512 bytes of stack are the author's number. -/
def memcmp : Assumption := { entry := .at_ 0x408c80, room := 512, calls := [0x4008b8], says := .library .memcmp }
/-- x0, x1: two areas of x2 bytes each. They are only read, so they may overlap. -/
abbrev header : Header :=
  { code := fun _ => code, arrays := [⟨1, .reg 0, .reg 2, .read⟩, ⟨1, .reg 1, .reg 2, .read⟩], assumed := [memcmp], free18 := true, kept := 18, answer := .bits 0 0 32 }
/-- 1 if the first area is smaller at the first byte where the two differ (bytes counted from 0 to 255), otherwise 0. -/
def value (x : header.Seen) (m : header.Held) : End header :=
  .returns ⟨if List.Lex (fun a b : BitVec (1 * 8) => a.toNat < b.toNat) m.arrays.1 m.arrays.2.1 then 1#32 else 0#32, (), ⟨(), ((), ((), ())), (), (), (), ()⟩, []⟩
/-- Which calls the claim is about: neither of the two is at address 0, also for n = 0. C asks for that, and the contract of `memcmp` does. -/
def allowed (x : header.Seen) (_ : header.Held) : Prop := x.x 0 ≠ 0#64 ∧ x.x 1 ≠ 0#64
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.less_bytes

private theorem lendBytes {r : Nat} {E : Env} {s : State} {L : BitVec 64 → Prop}
    {room : Nat} {xs : List (BitVec (1 * 8))}
    (given : ArrayGiven ⟨1, .reg r, .reg 2, .read⟩ E s xs)
    (nz : arg 64 s r ≠ 0#64)
    (clear : ∀ i < xs.length, ¬ Library.Stack room s (arg 64 s r + BitVec.ofNat 64 i))
    (away : ∀ i < xs.length, ¬ L (arg 64 s r + BitVec.ofNat 64 i)) :
    Library.C.Lent L room s (arg 64 s r) xs := by
  have low : (arg 64 s r).toNat + 1 * xs.length ≤ 2^55 := given.low
  obtain ⟨grant, words⟩ := given.read (.inl rfl)
  refine ⟨nz, ⟨by omega, fun i hi => ?_, clear⟩, away⟩
  have view := words i hi
  have small : i < 1 * xs.length := by omega
  refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
  · have w := view j hj
    rw [Nat.one_mul, List.getElem?_eq_getElem hi, Option.getD_some] at w
    exact w
  · obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero]
    exact grant.normal i small
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le ((arg 64 s r).toNat + i % 2^64) (2^64)
    have := Nat.mod_le i (2^64)
    omega

private theorem sign (x : BitVec 32) :
    (Bitfield.result false true x x 31 31 (BitVec.allOnes 32) 1#32).setWidth 64 =
      if x.toInt < 0 then 1#64 else 0#64 := by
  have bit : (ArmFull.Functions.ROR x 31).getLsbD 0 = decide (x.toInt < 0) := by
    rw [← BitVec.msb_eq_toInt, BitVec.msb_eq_getLsbD_last]
    change ((x >>> 31) ||| (x <<< 1)).getLsbD 0 = x.getLsbD 31
    simp
  simp only [Bitfield.result, ite_true, Bool.false_eq_true, ite_false,
    BitVec.and_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i = 0
  · subst i; split <;> simp_all
  · split <;> simp [h]

private def masks31 : BitVec 32 × BitVec 32 :=
  (Bitfield.masks ⟨0, 0, 31, 31, 0, 0⟩).get (by decide +kernel)

private theorem extractSign (g : Vector (BitVec 64) 31) :
    KitL1.bitfieldG false true ⟨0, 0, 31, 31, 0, 0⟩ masks31.1 masks31.2 g =
      if (g[0].setWidth 32).toInt < 0 then 1#64 else 0#64 := by
  have masks : masks31 = (BitVec.allOnes 32, 1#32) := by decide +kernel
  rw [masks]
  exact sign (g[0].setWidth 32)

private theorem selected (w : StateSnap) (lo hi : BitVec 64) :
    (path1.out image w lo hi).g =
      ((w.g.setIfInBounds 0 (if (w.g[0].setWidth 32).toInt < 0 then 1#64 else 0#64)).setIfInBounds 29 lo).setIfInBounds 30 hi := by
  exact congrArg (fun x => ((w.g.setIfInBounds 0 x).setIfInBounds 29 lo).setIfInBounds 30 hi)
    (extractSign w.g)

theorem works : WorksJoint header ((), ()) 0 allowed (fun _ _ => 528) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, ⟨_, _, _, _, _, _, text, _⟩, ok, lent, apart, library, away, _⟩ := prem
  obtain ⟨lasts, starts⟩ := library rfl
  have stack : StackGiven (16 + 512) E s := lent (show (528 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  have stackArea : (⟨true, below s 528, 528⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_self ..
  have textArea : (⟨false, arg 64 s 0, 1 * m.arrays.1.length⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have secondArea : (⟨false, arg 64 s 1, 1 * m.arrays.2.1.length⟩ : Area) ∈ header.allAreas 0 s hid 528 m := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have own16 : ∀ q, Library.Stack 528 s q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    ⟨_, List.mem_append_left _ stackArea, h⟩
  have frameIn : ∀ q, InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 q → InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own) q := fun q h =>
    own16 q (Library.frame_stack (F := 16) (room := 512) h)
  have wide : ∀ {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16) p n a →
      CertiFFI.Card.Interrupt.SpanAt (InAreas (header.allAreas 0 s hid 528 m ++ header.errnoArea own)) p n a := fun h => ⟨h.low, h.aligned, fun i hi => frameIn _ (h.covers i hi)⟩
  have libraryStack : ∀ q, own.whole q → ¬ Library.Stack 528 s q := fun q w h => away rfl _ stackArea q h w
  -- every end: the registers `g` and the memory `V` at the return
  have finish : ∀ (h : History) (t : State) (g : Vector (BitVec 64) 31) (V : Bytes), t.regs._PC = E.ret → Library.LowFloats s t → atState s g s.regs.SP_EL0 none V t →
      reg 32 g 0 = (if List.Lex (fun a b : BitVec (1 * 8) => a.toNat < b.toNat) m.arrays.1 m.arrays.2.1 then 1#32 else 0#32) → (∀ j (hj : j < 31), 19 ≤ j → g[j] = s.regs.gpr[j]) →
      (∀ q, ¬ own.whole q → ¬ Library.Stack 528 s q → V q = memory s q) →
      ((true = true → header.Follows 0 own E (exactly value) s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
        header.Holds 0 s own m 528 (header.allAreas 0 s hid 528 m ++ header.errnoArea own) [] h t e) := by
    intro h t g V stop floats snap result kept others
    refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, g, V, rfl, snap, ?_, by simp [AllPoint], result, nofun, trivial, trivial, ?_, trivial, ⟨trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    · exact fun j hj ge ne => kept j hj (by have : (18 : Nat) ≤ j := ge; omega)
    · exact fun q none notOwn => others q notOwn fun h => none _ (List.mem_append_left _ stackArea) rfl h
  refine Rest.ends (far := Assumption.far 0 own s memcmp) (more := []) start (startSnap s) fun low link => ?_
  have given0 : ArrayGiven ⟨1, .reg 0, .reg 2, .read⟩ E s m.arrays.1 := text.1
  have clear0 : ∀ i < m.arrays.1.length, ¬ Library.Stack 528 s (arg 64 s 0 + BitVec.ofNat 64 i) := by
    intro i hi bad
    obtain ⟨j, hj, e⟩ := bad
    rcases apart 0 1 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_pos _)) (by decide) with h | h | h | h
    · exact absurd (show true = false from h.1) (by decide)
    · have far : 528 ≤ (arg 64 s 0 + BitVec.ofNat 64 i - below s 528).toNat := h i (by show i < 1 * _; omega)
      rw [e] at far
      unfold below at far
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
      omega
    · exact absurd h.1 (by simp)
    · exact absurd h (by simp)
  have area0 := lendBytes (L := own.whole) (room := 16 + 512) given0 ok.1 clear0 fun i hi => away rfl _ textArea _ ⟨i, by show i < 1 * _; omega, rfl⟩
  have given1 : ArrayGiven ⟨1, .reg 1, .reg 2, .read⟩ E s m.arrays.2.1 := text.2.1
  have clear1 : ∀ i < m.arrays.2.1.length, ¬ Library.Stack 528 s (arg 64 s 1 + BitVec.ofNat 64 i) := by
    intro i hi bad
    obtain ⟨j, hj, e⟩ := bad
    rcases apart 0 2 (Nat.succ_pos _) (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))) (by decide) with h | h | h | h
    · exact absurd (show true = false from h.1) (by decide)
    · have far : 528 ≤ (arg 64 s 1 + BitVec.ofNat 64 i - below s 528).toNat := h i (by show i < 1 * _; omega)
      rw [e] at far
      unfold below at far
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at far
      omega
    · exact absurd h.1 (by simp)
    · exact absurd h (by simp)
  have area1 := lendBytes (L := own.whole) (room := 16 + 512) given1 ok.2 clear1 fun i hi => away rfl _ secondArea _ ⟨i, by show i < 1 * _; omega, rfl⟩
  have sp0 : (initial s).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := FrameSlots.top _ _
  have loc1 : (initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have acc1 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc1
  refine Rest.own (path0.body (img := image) l good det s _ (initial s) (wide acc1.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc1.2) ?_
  have regs : ∀ j (hj : j < 31), j ≠ 29 → (path0.out image (initial s)).g[j] = s.regs.gpr[j] := by
    intro j hj ne
    change (s.regs.gpr.setIfInBounds 29 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have x0 : (path0.out image (initial s)).g[0] = s.regs.gpr[0] := regs 0 (by decide) (by decide)
  have x1 : (path0.out image (initial s)).g[1] = s.regs.gpr[1] := regs 1 (by decide) (by decide)
  have count0 : s.regs.gpr[2].toNat = m.arrays.1.length := given0.count
  have count1 : s.regs.gpr[2].toNat = m.arrays.2.1.length := given1.count
  have x2 := regs 2 (by decide) (by decide)
  have spB : (path0.out image (initial s)).sp = s.regs.SP_EL0 - BitVec.ofNat 64 16 := Eq.trans (show _ = _ from loc1) (BitVec.add_zero _)
  have pair := FrameSlots.storePair (V := (initial s).V) ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl) ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) loc1
  have slot29 : Saved.Spill (path0.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := pair.1
  have slot30 : Saved.Spill (path0.out image (initial s)).V ((s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := pair.2
  have view1 : (path0.out image (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  have mem : Versions.Effect (memory s) (path0.out image (initial s)).V (s.regs.SP_EL0 - BitVec.ofNat 64 16) 16 := by
    rw [view1]; exact FrameSlots.effect (V := (initial s).V) (fun _ _ => rfl) (by decide) (by decide) loc1 _
  have far := Library.outside_frame (room := 512) mem
  -- bl memcmp
  have at2 : site image 2 = 0 + BitVec.ofNat 64 0x4008b8 := by decide +kernel
  have at3 : 0 + BitVec.ofNat 64 0x4008b8 + 4#64 = site image 3 := by decide +kernel
  obtain ⟨there, _, assume⟩ := assume (show (0 + BitVec.ofNat 64 0x408c80 : BitVec 64) ≠ 0#64 by decide)
  have old := Library.Site.of (library := [0 + BitVec.ofNat 64 0x408c80]) (target := 0 + BitVec.ofNat 64 0x408c80) (i := 2) l good (by decide +kernel) there (List.mem_cons_self ..) stack spB (by decide) (by decide) (by decide)
  rw [at2]
  have here2 : Layout.pc code.pc code.text 2 = 0 + BitVec.ofNat 64 0x4008b8 := by decide +kernel
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 2 = 0 + BitVec.ofNat 64 0x4008b8 from here2] at old
  refine Rest.memcmp (k := 0) (c := memcmp.contract () header.caller 0 own []) (distance := 0x408c80) good det (lasts rfl) starts
    (fun v came due owes => (assume .call 0x4008b8 (List.mem_singleton.mpr rfl) [] v came due owes nofun).1) ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old.row, old.resume, old.stack, old.below, old.level⟩
    (xs := m.arrays.1) (ys := m.arrays.2.1)
    (by rw [x2]; exact count0) (count1.symm.trans count0)
    (by rw [x0]; exact source_later area0 spB fun q _ n => far q n)
    (by rw [x1]; exact source_later area1 spB fun q _ n => far q n)
    (Says.Is.quiet (a := memcmp) rfl () header.caller 0 own []) ?_
  intro v d w _ w0 behind
  rw [at3]
  have errnoClear : ∀ q, own.whole q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun q o f => libraryStack q o (Library.frame_stack (room := 512) f)
  have back29 := behind.slot spB small errnoClear (by decide) slot29
  have back30 := behind.slot spB small errnoClear (by decide) slot30
  have sp4 : (path1.after3 image w).sp = (s.regs.SP_EL0 - BitVec.ofNat 64 16) + BitVec.ofNat 64 0 := (behind.sp.trans spB).trans (BitVec.add_zero _).symm
  have acc5 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) sp4
  refine Rest.own (path1.body (img := image) l good det s _ w s.regs.gpr[29] s.regs.gpr[30] (wide acc5.1) (FrameSlots.aligned grant 0 (by decide) sp4) (FrameSlots.readPair grant (by decide) sp4 back29 back30)) ?_
  have val := selected w s.regs.gpr[29] s.regs.gpr[30]
  have spEnd : (path1.out image w s.regs.gpr[29] s.regs.gpr[30]).sp = s.regs.SP_EL0 := (FrameSlots.move sp4 (by decide +kernel)).trans (FrameSlots.top _ _).symm
  refine Rest.finish good det (Layout.checkedRet l (i := 5) (by decide +kernel)) low link (by rw [val]; simp) fun t stop floats snap =>
    finish _ t _ _ stop floats ⟨snap.1, snap.2.1, snap.2.2.1.trans spEnd, trivial, snap.2.2.2.2⟩ ?_ ?_ ?_
  · rw [val]
    by_cases h : List.Lex (fun a b : BitVec (1 * 8) => a.toNat < b.toNat) m.arrays.1 m.arrays.2.1
    · rw [ite_eq_left (w0.mpr h), ite_eq_left h]; simp [reg]
    · rw [ite_eq_right (mt w0.mp h), ite_eq_right h]; simp [reg]
  · intro j hj ge
    rw [val]
    by_cases e30 : j = 30
    · subst e30; simp
    by_cases e29 : j = 29
    · subst e29; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact (behind.saved j hj ge e30).trans (regs j hj e29)
  · intro q notOwn noS
    exact (behind.same q notOwn fun h => noS (Library.lent_in (F := 16) spB h)).trans (far q noS)

#print axioms CertiFFI.Card.Tests.LessBytes.works
end CertiFFI.Card.Tests.LessBytes
end
