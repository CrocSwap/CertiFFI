/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Adds.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
noncomputable section

/-! ## EndsDemo -/
section
namespace CertiFFI.Card.Tests.Adds.Demo
open CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x9000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 :=
  if 0x80000594 ≤ i ∧ i < 0x800005ec then wordByte words_ (i - 0x80000594) else
  0#8
def sites : List Nat := (List.range 22).map (0x80000594 + 4 * ·) ++ [0x80000560]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [3, 4, 5, 6, 7]
abbrev machine := Platform.Linked.outputEnv page sites home 12288 112
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 12288 20480 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 12288 ∨ 12288 + 112 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 3).setIfInBounds 1 7).setIfInBounds 30 home, 0x3070, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x80000594#64
theorem sp : start.regs.SP_EL0 = 0x3070#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc (code base).pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
abbrev plan := Steps.adds.accessPlan base
theorem loaded : Claim.Loaded plan machine (header.code base :: header.reaches base) :=
  Steps.adds.loaded (by decide) (by decide) fn_code
theorem called : machine.code (base + BitVec.ofNat 64 0x560) 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => base + BitVec.ofNat 64 0x560) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x80000594) rfl checked (by decide +kernel)
  exact (show Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000594 by decide +kernel) ▸ h
theorem stack : StackGiven 112 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x80000594#64 writable 12288 112 (by decide) (by decide) (by decide +kernel) rfl

def own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := fun _ => False }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩

theorem possible : helper.says.Possible 64 header.library (exactly addModel) := by
  let args0 : SynCore.Input := ⟨page, Vector.replicate 31 0, 0x3040, false, 0#2⟩
  let v := @Platform.Linked.state args0 mapping 0x80000560#64
  have g : Access.WriteGrant machine v 0#64 0 := by
    refine ⟨⟨by decide, ?_⟩, ?_, ?_⟩
    · intro j hj; exact False.elim (Nat.not_lt_zero _ hj)
    · intro j hj; exact False.elim (Nat.not_lt_zero _ hj)
    · intro j hj; unfold IsaWitness.Release.Export.KitMem.InFoot at hj; omega
  have x0 : arg 64 v 0 = 0#64 := by decide +kernel
  refine ⟨base, own, [], machine, v, ⟨rfl, by decide⟩, ?_, nofun, row 0, ?_, ?_, nofun⟩
  · intro w hw
    cases List.mem_singleton.mp hw
    simp [RegBits.ok, Ranges.has]
  · refine ⟨trivial, ⟨⟨rfl, by decide +kernel, Nat.mod_one _, ?_, ?_⟩, trivial⟩,
      trivial, trivial, trivial, trivial⟩
    · intro _
      change Access.ReadGrant v (arg 64 v 0) 0 ∧ _
      rw [x0]
      exact ⟨⟨g.toNormal, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · intro _
      change Access.WriteGrant machine v (arg 64 v 0) 0
      rw [x0]
      exact g
  · intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine .inr (.inl ?_)
    exact fun _ h => False.elim (Nat.not_lt_zero _ h)
end CertiFFI.Card.Tests.Adds.Demo
end

/-! ## EndsExample -/
section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Demo
theorem answer :
    (header.seen start).x 0 = 3#64 ∧ (header.seen start).x 1 = 7#64 ∧
    value (header.seen start) held = .returns ⟨16#64, (), ⟨(), (), (), (), (), ()⟩, []⟩ :=
  ⟨rfl,rfl,rfl⟩

theorem apart (meet : List (Nat × Nat × Meet)) (a : Area) : ApartAll meet [a] := by
  intro i j hi hj h
  have : j < 1 := hj
  omega

theorem example_ : Example header .anywhere true none none models
    (fun _ _ => True) (fun _ _ => 112) 112 (exactly value) := by
  refine ⟨base, plan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded, safe,
    Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, answer.2.2.symm, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_,
    ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, apart _ _, ?_, nofun,
    apart _ _, nofun, nofun, nofun, ?_, nofun, by unfold Header.Distinct; decide⟩
  · intro a ha _
    cases List.mem_singleton.mp ha
    refine ⟨⟨_, called⟩, show base + BitVec.ofNat 64 0x560 ≠ home by decide, ?_⟩
    change ∀ (c : Area), c ∈ [⟨true, 12288#64, 112⟩] → ∀ i < 4, ¬ bytes c.start c.size (0x80000560#64 + BitVec.ofNat 64 i)
    intro c mc i hi
    cases List.mem_singleton.mp mc
    rintro ⟨j,hj,e⟩
    have e := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj
    omega
  · refine ⟨nofun, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    intro w hw
    change w ∈ [⟨0,0,64,[]⟩, ⟨1,0,32,[]⟩] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [RegBits.ok, Ranges.has]
  · intro _
    unfold Header.Small
    decide +kernel
  · exact fun _ => ⟨nofun, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
end Demo

theorem result : Statement := by
  unfold Statement
  refine { sound := sound
           settled := nofun
           fair := fun _ => ⟨⟨fair, Demo.possible⟩, trivial⟩
           outside := ?_
           aligned := fun _ _ _ => by rfl
           byArguments := rfl
           dataAligned := rfl
           bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl _, rfl⟩
           told := rfl
           shiftsTold := rfl
           returns := ⟨(), Demo.example_⟩
           leaves := fun i => i.elim0
           pointers := ?_
           works := fun _ => works }
  · intro base _ low
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a m d e
      cases List.mem_singleton.mp m
      cases e
      intro fn mf
      cases List.mem_singleton.mp mf
      left
      change (base + 1376#64).toNat + 4 ≤ (base + 1428#64 + 0#64 + 0#64).toNat
      simp only [BitVec.add_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro a m d md
      cases List.mem_singleton.mp m
      cases List.mem_singleton.mp md
      exact ⟨code base, List.mem_cons_self .., 15, by change (16 : Nat) < 22; decide, (atCall base).symm⟩
  · intro k a h p
    match k, h with
    | 0, h => cases h; cases p
    | k + 1, h => cases h
end CertiFFI.Card.Tests.Adds
end

/-- What `check` prints as the example: the certificate itself. -/
theorem CertiFFI.Card.Tests.Adds.Example.runs : CertiFFI.Card.Tests.Adds.Statement := CertiFFI.Card.Tests.Adds.result
end
