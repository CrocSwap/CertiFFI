/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.keep.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.PlatformVectorEntry
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `keep`: the file loaded at 0, the word at 2^32 is a NaN with a payload, `to` lies 8 bytes behind it, and the function behind x2 is one real RET at 0x600. Then the whole certificate.
At the end two facts about this call: `copies`, what really stands at `to` afterwards, and `not_zero`: the claim "at the end `*to` is 0" is FALSE. -/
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
variable {E : Env} {s v t : State} {pc : BitVec 64}

theorem retAll {h : History} {c : Library.Contract} {n : Nat}
    (way : Library.Way (Library.Until E v) 1 v t) (back : Library.Back c E n v t) :
    Behaves .quiet false .call c E n v Own.none h := by
  have ret : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t := ⟨back.ready.1, back.sp⟩
  refine ⟨⟨t, .none, ⟨ret, 1, way⟩, rfl⟩, ?_⟩
  rintro d _ ⟨⟨home, k, other⟩, _⟩
  obtain ⟨_,_,_,p,_,a⟩ := way 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_,_,_,q,_,b⟩ := other 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain rfl := (Library.first_unique p q a b (.inl ret) (.inl home)).1
  exact ⟨back,nofun⟩

theorem leaf {h : History} {base : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code) (code : E.code pc retX30Word)
    (here : At E pc v) (resume : ∃ w, E.code v.regs.gpr[30] w) (ne : pc ≠ v.regs.gpr[30]) :
    Behaves .quiet false .call (callback.contract anyWord header.caller base Own.none h) E 512 v Own.none h := by
  have row : Return.RetRow (fun _ => some (.ret ⟨30⟩,1)) E pc := ⟨code, 1, rfl⟩
  obtain ⟨t,moved,ready,snap,log⟩ := Return.internal (scope := fun _ => False) good det row resume here (startSnap v) rfl
  refine retAll (retWay moved (fun bad => ne (here.1.symm.trans bad)))
    ⟨ready, snap.1, snap.2.2.1, ?_, low_run moved, fun q hq _ _ => snap.2.2.2.2 q hq, ?_⟩
  · intro j hj _ _
    rw [snap.2.1]; rfl
  · refine ⟨⟨nofun, ?_⟩, nofun, ?_, fun fp => moved.extra.1.trans fp⟩
    · intro E' m found
      have src : BlockGiven (cell 0 .update) E' v m.blocks.1 := found.1.1
      have view := single.mp (src.read (.inr rfl)).2.1
      refine ⟨⟨(), (), ⟨(m.blocks.1,()),(),(),(),(),()⟩, []⟩, rfl, trivial, trivial,
        ⟨written ?_,trivial⟩,trivial,trivial,trivial,trivial,trivial⟩
      exact view.carry fun i hi => snap.2.2.2.2 _ (Library.untagged_at src.low hi)
    · intro on
      exact (SimdRecord.scalarSnap (OSWitness.Standard.v1QuietK 0 0) det code
        (Or.inl ⟨SimdRecord.retNoRaise, SimdRecord.retKeepsControls⟩) here moved
        (v := IsaWitness.Std.Simd.bank v) ⟨startSnap v,rfl,on⟩ snap).2.2

theorem realPointer {base : BitVec 64} (good : E.Safe) (det : CodeDet E.code)
    (codeAt : E.code s.regs.gpr[2] retX30Word)
    (sep : Through.Apart s.regs.gpr[2] [code base])
    (ne : s.regs.gpr[2] ≠ base + BitVec.ofNat 64 0x5b8 + 4#64)
    (page : el0FetchGuarded? (seeReset s) s.regs.gpr[2] = some false) :
    callback.Holds anyWord header.caller base Own.none E s [code base] [callback.far base Own.none s]
      (header.scope (cells s) []) 0 := by
  intro _
  refine ⟨⟨_,codeAt⟩,fun _ => sep,?_⟩
  intro how d hd h v came due _ _
  cases how with
  | inner => cases hd
  | last => cases hd
  | call =>
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨u, _, here, step, walk⟩ := came
    have c : Through.Calls E s.regs.gpr[2] u v := step
    have w : Walks (seeReset s) (seeReset v) := walk
    have lr : v.regs.gpr[30] = base + BitVec.ofNat 64 0x5b8 + 4#64 := by rw [c.link,here.1]
    refine ⟨leaf good det codeAt (c.there.at_ (w.unguarded page)) due.home (by rw [lr]; exact ne),?_⟩
    exact fun _ _ _ => ⟨⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, trivial⟩
end

namespace Concrete
open Platform.Linked
abbrev dataAt : Nat := 0x100000000
abbrev home : BitVec 64 := 0x5000
abbrev nan : BitVec 64 := 0x7ff8000000000042
def page (i : Nat) : BitVec 8 :=
  if i ≥ dataAt then nan.extractLsb' (8 * (i - dataAt)) 8 else
  if i ≥ 0x600 then (0xd65f03c0#32).extractLsb' (8 * (i - 0x600)) 8 else
  (listing.words ((i - 0x5a0) / 4)).extractLsb' (8 * (i % 4)) 8
def sites : List Nat := (List.range 12).map (0x5a0 + 4 * ·) ++ [0x600]
def map_ : Mapping := mappingFor sites dataAt [0x100000]
abbrev machine := outputEnv page sites home dataAt 560
abbrev args : SynCore.Input := ⟨page, ((((Vector.replicate 31 0).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000008).setIfInBounds 2 0x600).setIfInBounds 30 home, 0x100000230, false, 0#2⟩
abbrev start : State := @Fp.state args map_ 0x5a0
theorem checked : valid map_ page sites home = true := by decide +kernel
theorem writable : map_.outputOK dataAt 4096 = true := Mapping.output_of_pages (by decide +kernel)
theorem good : machine.Safe := by
  apply outputSafe checked (by decide)
  have h : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 560 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
theorem entered : At machine 0x5a0 start :=
  Fp.initialAt (d := args) (i := 0x5a0) rfl checked (by decide +kernel)
theorem layout : Claim.Loaded (accessPlan 0) machine [code 0] :=
  loaded rfl (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code 0).pc listing)
    (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem window : ByteBudget machine start 0x100000000 560 :=
  Fp.budget (d := args) (byteBudget (d := args) (bytes := page) (sites := sites) (ret := home)
    0x5a0 writable dataAt 560 (by decide) (by decide) (by decide +kernel) rfl)
theorem stack : StackGiven 544 machine start :=
  ⟨window.slice 1 544 (by decide), by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem read : ReadOK start (memory start) 0x100000000 8 nan :=
  Fp.readWord (d := args) map_ 0x5a0 dataAt nan rfl (by decide +kernel) (by decide +kernel)
def word (x : BitVec 64) : Contents parts := (Vector.replicate 1 x, ())
def held : header.Held := ⟨(word nan,word 0,()),(),(),(),(),(),()⟩
theorem source : BlockGiven (cell 0 .update) machine start (word nan) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ => ?_,
    fun _ => (Access.WriteGrant.ofByteBudget window).sub 0 8 (by decide)⟩
  refine ⟨⟨⟨read.low,read.normal⟩, ?_⟩,single.mpr read.bytes, ⟨fun _ _ => .inl rfl, trivial⟩⟩
  intro i hi
  exact (congrArg Option.isSome (read.bytes i hi)).trans rfl
theorem dest : BlockGiven (cell 1 .fill) machine start (word 0) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => absurd h (by decide),
    fun _ => (Access.WriteGrant.ofByteBudget window).sub 8 8 (by decide)⟩
theorem openPage : el0FetchGuarded? (seeReset start) start.regs.gpr[2] = some false := by
  change el0FetchGuarded? (seeReset start) 0x600#64 = some false
  rw [Fp.reset (d := args), Fp.unguarded (d := args)]
  exact (Mapping.byteOfRange (show map_.rangeOK 0x600 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x5a0
theorem target : machine.code start.regs.gpr[2] retX30Word :=
  ⟨0x600, by decide +kernel, rfl, by decide +kernel⟩
theorem outside : Through.Apart start.regs.gpr[2] [code 0] := by
  intro c h
  obtain rfl := List.mem_singleton.mp h
  exact .inr (by decide +kernel)

theorem apart : ApartAll [] (cells start) := by
  intro i j hi hj lt
  have hj' : j < 3 := hj
  have cases_ : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
  rcases cases_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    right; left
    intro k hk
    change k < 8 at hk
  · change 544 ≤ (0x100000000#64 + BitVec.ofNat 64 k - 0x100000010#64).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · change 544 ≤ (0x100000008#64 + BitVec.ofNat 64 k - 0x100000010#64).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · change 8 ≤ (0x100000008#64 + BitVec.ofNat 64 k - 0x100000000#64).toNat
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- This call really comes to the function behind x2. -/
theorem used : ∃ v, Comes .quiet [callback.far 0 Own.none start] Own.none machine start (.behind (.reg 2)) .call (0#64 + BitVec.ofNat 64 0x5b8) start.regs.gpr[2] [] v ∧
    Owed machine start (.behind (.reg 2)) .call start.regs.gpr[2] 512 v ∧ (contract 0 Own.none).Owes 512 machine v := by
  have det_ : CodeDet machine.code := Platform.Linked.det checked
  have sep : ApartAll [] (cells start) := apart
  have left : Versions.Apart (below start 544) 544 start.regs.gpr[0] 8 := apartAt sep 0 1 (by simp [cells]) (by simp [cells]) (by decide) rfl
  refine Classical.byContradiction fun no => ?_
  have l : Steps.keep.Loaded (image 0) (accessPlan 0) machine := layout
  have all := enter (fars := [callback.far 0 Own.none start]) (Done := fun _ _ => False) l good det_ (Library.StackGiven.frame (F := 32) (room := 512) stack (by decide) (by decide)) source left fun _ effect =>
    (reached l good det_ Own.none held source left stack ⟨_, target⟩ effect (height (image 0) start) (callReg (image 0) start)).resolve_left no
  obtain ⟨_, _, _, bad⟩ := Sure.way (all start ⟨rfl, .start⟩ entered ⟨⟨startSnap start, rfl, Fp.enabled (d := args) map_ _⟩, rfl⟩)
  exact bad

/-- ONE call in which all premises hold. -/
theorem call {full : Bool} {used_ : Option Nat} (which : used_ = none ∨ used_ = some 0) : Joint.Example header .anywhere full used_ none models allowed (fun _ _ => 544) 544 value := by
  have det_ : CodeDet machine.code := Platform.Linked.det checked
  have ptr := realPointer (base := 0) good det_ target outside (by decide +kernel) openPage
  refine ⟨0, accessPlan 0, machine, start, Own.none, (), held, ⟨rfl, by decide⟩, layout, good, det_, entered,
    by decide, rfl, ⟨[], _, fun _ => rfl, ⟨word nan,rfl⟩, trivial⟩, nofun,
    fun _ => Fp.enabled (d := args) map_ _, nofun, ⟨fun _ => ptr, trivial⟩, ?_,
    ?_, ?_, ?_, by decide +kernel, fun _ => stack, rfl, apart, fun _ => (by unfold Header.Small; decide +kernel), nofun, apart, nofun, nofun, nofun, ?_, nofun, ?_⟩
  · intro k e
    rcases which with w | w
    · rw [w] at e; cases e
    · rw [w] at e; cases e
      obtain ⟨v, a, b, c⟩ := used
      exact ⟨.call, 0x5b8, List.mem_singleton_self _, [], v, a, b, c, nofun⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    nofun
  · exact ⟨nofun,nofun,trivial,rfl,nofun,⟨source,dest,trivial⟩,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · exact (by decide : 0x600#64 ≠ 0)
  · intro _
    refine ⟨?_,⟨?_,by decide +kernel,trivial⟩,trivial,trivial,nofun⟩
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact Nat.zero_lt_succ _
      · obtain rfl := List.mem_singleton.mp h
        exact Nat.zero_lt_succ _
    · intro a mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact Nat.le_refl _
      · obtain rfl := List.mem_singleton.mp h
        exact (by decide : 2^32 ≤ (0x100000008#64).toNat)
  · unfold Header.Distinct; decide +kernel

end Concrete
theorem fair : (Says.described desc).Fair anyWord := by
  refine ⟨nofun, fun _ m _ => ⟨⟨⟨(), (), ⟨(m.blocks.1, ()), (), (), (), (), ()⟩, []⟩, rfl⟩, fun out _ => ⟨⟨fun _ => rfl, trivial⟩, ⟨⟨fun _ _ => .inl rfl, trivial⟩, trivial⟩, trivial⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
theorem possible : (Says.described desc).Possible 512 header.library anyWord := by
  obtain ⟨v, _, _, owes⟩ := Concrete.used
  exact ⟨0, Own.none, [], Concrete.machine, v, ⟨rfl, by decide⟩, owes.1⟩

theorem places (base : BitVec 64) : MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
  · intro a mem d no
    cases List.mem_singleton.mp mem; cases no
  · intro a mem d place
    cases List.mem_singleton.mp mem
    cases List.mem_singleton.mp place
    exact ⟨code base, List.mem_cons_self, 6, (by show 7 < 12; decide), by show _ = base + 0x5a0#64 + 0#64 + 24#64; rw [BitVec.add_zero, BitVec.add_assoc]; rfl⟩

/-- The certificate, for every load address. CONDITIONAL on the function behind x2. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 544) 544 none (fun _ => value) where
  sound := sound
  settled := nofun
  fair _ := ⟨⟨fair, possible⟩, trivial⟩
  outside := fun base _ _ => places base
  aligned := fun base _ _ => (by decide +kernel : (((List.range 12).all fun i => width i == Claim.align (listing.op i)) && true) = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Concrete.call (.inl rfl)⟩
  leaves i := i.elim0
  pointers := by
    intro k a some_ _
    match k, some_ with
    | 0, _ => exact ⟨(), none, Concrete.call (.inr rfl)⟩
  works := fun _ base _ _ => works base
theorem Example.can_hold : ∃ _ : Unit, Joint.Example header .anywhere true none none models allowed (fun _ _ => 544) 544 value := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] allowed (fun _ _ => 544) 544 none (fun _ => value) := result

/-- WRONG CLAIM 1: at the end `*to` is 0. -/
def zero (_ : header.Seen) (_ : header.Held) (e : End header) : Prop :=
  ∃ y : Contents parts, e = .returns ⟨(), (), ⟨(y, Concrete.word 0, ()), (), (), (), (), ()⟩, []⟩

/-- The eight bytes at `to`, in the state where the function has come back. -/
theorem ending {v : header.Seen → header.Held → End header → Prop} {z : Contents parts}
    (w : WorksJoint header models 0 allowed (fun _ _ => 544) none v)
    (is : ∀ a e, v a Concrete.held e → ∃ y : Contents parts, e = .returns ⟨(), (), ⟨(y, z, ()), (), (), (), (), ()⟩, []⟩) :
    ∃ t n, Library.Way (Library.Home Concrete.machine Concrete.start) n Concrete.start t ∧ Library.Home Concrete.machine Concrete.start t ∧
      Versions.wordView (memory t) 0x100000008#64 8 z.1[0] := by
  have det_ : CodeDet Concrete.machine.code := Platform.Linked.det Concrete.checked
  have ptr := realPointer (base := 0) Concrete.good det_ Concrete.target Concrete.outside (by decide +kernel) Concrete.openPage
  have r := w.2 (accessPlan 0) Concrete.machine Concrete.start Concrete.layout Concrete.good det_ Concrete.entered Own.none () Concrete.held
    ⟨nofun, ⟨ptr, trivial⟩, nofun, ⟨nofun, nofun, trivial, rfl, nofun, ⟨Concrete.source, Concrete.dest, trivial⟩, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      (by decide : 0x600#64 ≠ 0), fun _ => Concrete.stack, Concrete.apart, nofun, nofun, nofun, nofun⟩
  have sure := r (fun _ => Platform.Linked.Fp.enabled (d := Concrete.args) Concrete.map_ _) (by decide) rfl
  obtain ⟨h, t, n, way, _, _, e, model, arrives, holds⟩ := firstHome Concrete.good rfl rfl sure
  obtain ⟨y, rfl⟩ := is _ e model
  obtain ⟨g, V, _, ⟨_, _, sp, _, mem⟩, _, _, _, _, _, _, _, left⟩ := holds
  have block : WrittenBlock Concrete.start (cell 1 .fill) V z := left.1.2.1
  have bytes : Versions.wordView V 0x100000008#64 8 z.1[0] := single.mp block.1
  exact ⟨t, n, way, ⟨(arrives rfl).1, sp⟩, fun i hi =>
    (mem _ (Library.untagged_at (p := 0x100000008#64) (n := 8) (by decide) hi)).trans (bytes i hi)⟩

/-- WRONG CLAIM 1 IS FALSE: the true claim and this one speak about the same first return, and there `*to` has one value, 0x7ff8000000000042. -/
theorem not_zero : ¬ WorksJoint header models 0 allowed (fun _ _ => 544) none zero := by
  intro wrong
  obtain ⟨t, _, a, ta, right⟩ := ending (z := Concrete.word Concrete.nan) (works 0) (fun _ _ h => h)
  obtain ⟨u, _, b, ub, bad⟩ := ending (z := Concrete.word 0) wrong (fun _ _ h => h)
  obtain ⟨_, _, _, p, _, np⟩ := a 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_, _, _, q, _, nq⟩ := b 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain rfl := (Library.first_unique (D := Library.Home Concrete.machine Concrete.start) p q np nq ta ub).1
  have e := (right 0 (by decide)).symm.trans (bad 0 (by decide))
  exact absurd (Option.some.inj e) (by decide)

/-- With `ending`: the example call really comes back with the value that stood behind x0, bit for bit, a NaN here. -/
theorem copies : ∃ t n, Library.Way (Library.Home Concrete.machine Concrete.start) n Concrete.start t ∧ Library.Home Concrete.machine Concrete.start t ∧
    Versions.wordView (memory t) 0x100000008#64 8 0x7ff8000000000042#64 :=
  ending (z := Concrete.word Concrete.nan) (works 0) (fun _ _ h => h)

end OpenDoor.keep
end
