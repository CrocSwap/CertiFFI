/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.ask.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.PlatformVectorEntry
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `ask`: the file loaded at 0, and behind x0 one real RET at 0x600, a function that leaves d0 as it is. Then the whole certificate. -/
noncomputable section
namespace OpenDoor.ask
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
variable {E : Env} {s v : State} {pc : BitVec 64}

/-- What the example asks of the answer: nothing. Any function that returns fits, also a single RET. -/
def anything : Property := fun _ => True

theorem leafLast {h : History} {base : BitVec 64} (good : E.Safe) (det : CodeDet E.code) (codeAt : E.code pc retX30Word)
    (here : At E pc v) (lr : v.regs.gpr[30] = E.ret) (low : E.ret.toNat < 2^55) (ne : pc ≠ E.ret) (zero : v.regs.FPCR = 0#64) :
    Behaves .quiet false .last (callback.contract (replies anything) header.caller base Own.none h) E 512 v Own.none h := by
  obtain ⟨t, moved, stop, snap, _⟩ := Recorded.stepReturn (plan := fun _ => some (.ret ⟨30⟩,1)) (P := fun _ => False) (v := initial v) good det codeAt (by change (v.regs.gpr[30]).toNat < _; rw [lr]; exact low) lr here (startSnap v) rfl
  have way := retWay moved (fun bad => ne (here.1.symm.trans (bad.trans lr)))
  have ret : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t := ⟨stop.trans lr.symm, snap.2.2.1⟩
  refine ⟨⟨t, .none, ⟨ret, 1, way⟩, rfl⟩, ?_⟩
  rintro d _ ⟨⟨home, k, other⟩, _⟩
  obtain ⟨_,_,_,p,_,a⟩ := way 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_,_,_,q,_,b⟩ := other 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain rfl := (Library.first_unique p q a b (.inl ret) (.inl home)).1
  have all := fun on => SimdRecord.scalarSnap (OSWitness.Standard.v1QuietK 0 0) det codeAt
    (Or.inl ⟨SimdRecord.retNoRaise, SimdRecord.retKeepsControls⟩) here moved (v := IsaWitness.Std.Simd.bank v) ⟨startSnap v,rfl,on⟩ snap
  refine (show Through.BackHome _ E 512 v t from ⟨snap.1, ?_, low_run moved, fun q hq _ _ => snap.2.2.2.2 q hq, ?_⟩)
  · intro j hj _ _
    rw [snap.2.1]; rfl
  · refine ⟨⟨fun _ => moved.extra.1.trans zero, ?_⟩, nofun, fun on => (all on).2.2, fun fp => moved.extra.1.trans fp⟩
    intro E' m found
    refine ⟨⟨(), lane v 0 64, ⟨(),(),(),(),(),()⟩, []⟩, ⟨trivial, rfl⟩, trivial, ?_, trivial,trivial,trivial,trivial,trivial,trivial⟩
    have own := congrArg (fun z : BitVec 128 => z.extractLsb' 0 64) (moved.vec 0)
    simp only [BitVec.extractLsb'_extractLsb'_of_le (show 0 + 64 ≤ 128 by decide)] at own
    exact own

theorem realPointer {base : BitVec 64} (good : E.Safe) (det : CodeDet E.code) (codeAt : E.code s.regs.gpr[0] retX30Word)
    (sep : Through.Apart s.regs.gpr[0] [code base]) (low : E.ret.toNat < 2^55) (ne : s.regs.gpr[0] ≠ E.ret)
    (page : el0FetchGuarded? (seeReset s) s.regs.gpr[0] = some false) :
    callback.Holds (replies anything) header.caller base Own.none E s [code base] [callback.far base Own.none s]
      (header.scope [⟨true, below s 512, 512⟩] []) 0 := by
  intro _
  refine ⟨⟨_,codeAt⟩,fun _ => sep,?_⟩
  intro how d hd h v came due owes _
  cases how with
  | inner => cases hd
  | call => cases hd
  | last =>
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨u, _, _, step, walk⟩ := came
    have c : Through.Jumps E s.regs.gpr[0] u v := step
    have w : Walks (seeReset s) (seeReset v) := walk
    refine ⟨leafLast good det codeAt (landed_br c.there (w.unguarded page)) due.home.1 low ne (owes.1.2.1 rfl),?_⟩
    exact fun _ _ _ => ⟨⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, trivial⟩

namespace Concrete
open Platform.Linked
abbrev dataAt : Nat := 0x100000000
abbrev home : BitVec 64 := 0x5000
def page (i : Nat) : BitVec 8 :=
  if i ≥ dataAt then 0 else
  if i ≥ 0x600 then (0xd65f03c0#32).extractLsb' (8 * (i - 0x600)) 8 else
  (listing.words ((i - 0x5d0) / 4)).extractLsb' (8 * (i % 4)) 8
def sites : List Nat := [0x5d0, 0x5d4, 0x600]
def map_ : Mapping := mappingFor sites dataAt [0x100000]
abbrev machine := outputEnv page sites home dataAt 560
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x600).setIfInBounds 30 home, 0x100000230, false, 0#2⟩
abbrev start : State := @Fp.state args map_ 0x5d0
theorem checked : valid map_ page sites home = true := by decide +kernel
theorem writable : map_.outputOK dataAt 4096 = true := Mapping.output_of_pages (by decide +kernel)
theorem good : machine.Safe := by
  apply outputSafe checked (by decide)
  have h : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 560 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h
theorem entered : At machine 0x5d0 start := Fp.initialAt (d := args) (i := 0x5d0) rfl checked (by decide +kernel)
theorem layout : Claim.Loaded (accessPlan 0) machine [code 0] :=
  loaded rfl (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code 0).pc listing)
    (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem window : ByteBudget machine start 0x100000000 560 :=
  Fp.budget (d := args) (byteBudget (d := args) (bytes := page) (sites := sites) (ret := home)
    0x5d0 writable dataAt 560 (by decide) (by decide) (by decide +kernel) rfl)
theorem stack : StackGiven 512 machine start :=
  ⟨window.slice 3 512 (by decide), by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem openPage : el0FetchGuarded? (seeReset start) start.regs.gpr[0] = some false := by
  change el0FetchGuarded? (seeReset start) 0x600#64 = some false
  rw [Fp.reset (d := args), Fp.unguarded (d := args)]
  exact (Mapping.byteOfRange (show map_.rangeOK 0x600 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x5d0
theorem target : machine.code start.regs.gpr[0] retX30Word := ⟨0x600, by decide +kernel, rfl, by decide +kernel⟩
theorem outside : Through.Apart start.regs.gpr[0] [code 0] := by
  intro c h
  obtain rfl := List.mem_singleton.mp h
  exact .inr (by decide +kernel)
theorem apart : ApartAll [] [⟨true, below start 512, 512⟩] := by
  intro i j hi hj lt
  have : j < 1 := hj
  omega

/-- The premises can be met, and the function behind the pointer is a real one. -/
theorem used : ∃ v, Comes .quiet [callback.far 0 Own.none start] Own.none machine start (.behind (.reg 0)) .last (0#64 + BitVec.ofNat 64 0x5d4) start.regs.gpr[0] [] v ∧
    Owed machine start (.behind (.reg 0)) .last start.regs.gpr[0] 512 v ∧ (callback.contract (replies anything) header.caller 0 Own.none []).Owes 512 machine v :=
  reached anything 0 Own.none layout good (Platform.Linked.det checked) entered rfl rfl (Fp.enabled (d := args) map_ _) stack ⟨_, target⟩

theorem call {full : Bool} {used_ : Option Nat} (which : used_ = none ∨ used_ = some 0) : Joint.Example header .anywhere full used_ none (replies anything, ()) allowed (fun _ _ => 512) 512 (value anything) := by
  have det_ : CodeDet machine.code := Platform.Linked.det checked
  have ptr := realPointer (base := 0) good det_ target outside (by decide) (by decide +kernel) openPage
  refine ⟨0, accessPlan 0, machine, start, Own.none, (), ⟨(),(),(),(),(),(),()⟩, ⟨rfl, by decide⟩, layout, good, det_, entered,
    by decide, rfl, ⟨[], _, fun _ => rfl, ⟨(0 : BitVec 64),trivial,rfl⟩, trivial⟩, nofun,
    fun _ => Fp.enabled (d := args) map_ _, nofun, ⟨fun _ => ptr, trivial⟩, ?_,
    ?_, ?_, ?_, by decide +kernel, fun _ => stack, rfl, apart, fun _ => (by unfold Header.Small; decide +kernel), nofun, apart, nofun, nofun, nofun, ?_, nofun, ?_⟩
  · intro k e
    rcases which with w | w
    · rw [w] at e; cases e
    · rw [w] at e; cases e
      obtain ⟨v, a, b, c⟩ := used
      exact ⟨.last, 0x5d4, List.mem_singleton_self _, [], v, a, b, c, nofun⟩
  · intro a mem
    obtain rfl := List.mem_singleton.mp mem
    nofun
  · exact ⟨nofun,nofun,trivial,rfl,nofun,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  · exact (by decide : 0x600#64 ≠ 0)
  · exact fun _ => ⟨nofun,⟨nofun,by decide +kernel,trivial⟩,trivial,trivial,nofun⟩
  · unfold Header.Distinct; decide +kernel
end Concrete

/-- What the function behind the pointer may answer: any property that at least one number has. -/
abbrev Answers := { R : Property // ∃ y, R y }
theorem fair (R : Answers) : (Says.described desc).Fair (replies R.1) := by
  refine ⟨nofun, fun _ _ _ => ⟨?_, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨y, h⟩ := R.2
    exact ⟨⟨(), y, ⟨(), (), (), (), (), ()⟩, []⟩, h, rfl⟩
theorem possible (R : Answers) : (Says.described desc).Possible 512 header.library (replies R.1) := by
  obtain ⟨v, _, _, owes⟩ := reached R.1 0 Own.none Concrete.layout Concrete.good (Platform.Linked.det Concrete.checked) Concrete.entered rfl rfl (Platform.Linked.Fp.enabled (d := Concrete.args) Concrete.map_ _) Concrete.stack ⟨_, Concrete.target⟩
  exact ⟨0, Own.none, [], Concrete.machine, v, ⟨rfl, by decide⟩, owes.1⟩

theorem places (base : BitVec 64) : MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
  · intro a mem d no
    cases List.mem_singleton.mp mem; cases no
  · intro a mem d place
    cases List.mem_singleton.mp mem
    cases List.mem_singleton.mp place
    exact ⟨code base, List.mem_cons_self, 1, (by show 1 < 2; decide), by show _ = base + 0x5d0#64 + 0#64 + 4#64; rw [BitVec.add_zero, BitVec.add_assoc]; rfl⟩

def answer (R : Answers) : Models header.assumed := (replies R.1, ())
/-- The certificate, for every load address and every such property. CONDITIONAL on the function behind x0. -/
theorem result : CertifiedJoint header (Choice := Answers) .anywhere .back answer [] [] allowed (fun _ _ => 512) 512 none (fun R => value R.1) where
  sound := sound
  settled := nofun
  fair R := ⟨⟨fair R, possible R⟩, trivial⟩
  outside := fun base _ _ => places base
  aligned := fun base _ _ => (by decide +kernel : (((List.range 2).all fun i => width i == Claim.align (listing.op i)) && true) = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨⟨anything, ⟨0, trivial⟩⟩, Concrete.call (.inl rfl)⟩
  leaves i := i.elim0
  pointers := by
    intro k a some_ _
    match k, some_ with
    | 0, _ => exact ⟨⟨anything, ⟨0, trivial⟩⟩, none, Concrete.call (.inr rfl)⟩
  works := fun R base _ _ => works R.1 base
theorem Example.can_hold : ∃ R : Answers, Joint.Example header .anywhere true none none (answer R) allowed (fun _ _ => 512) 512 (value R.1) := result.returns
theorem Example.runs : CertifiedJoint header (Choice := Answers) .anywhere .back answer [] [] allowed (fun _ _ => 512) 512 none (fun R => value R.1) := result
end OpenDoor.ask
end
