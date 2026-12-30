/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.TwoWays.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `two_ways` in which all premises hold together, with ONE function that stands in the header twice. And the whole certificate. -/
noncomputable section
namespace CertiFFI.Card.Tests.TwoWays.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Tests.TwoWays.Steps.two_ways
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words
def page (i : Nat) : BitVec 8 := if 0x100007f0 ≤ i ∧ i < 0x10000810 then wordByte words_ (i - 0x100007f0) else 0#8
def sites : List Nat := (List.range 8).map (0x100007f0 + 4 * ·) ++ [0x10000840]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 7664 528
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7664 ∨ 7664 + 528 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, (Vector.replicate 31 0).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x100007f0#64
theorem sp : start.regs.SP_EL0 = 0x2000#64 := rfl
theorem fn_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := site image) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- An instruction stands at the start of the assumed function. Which one doesn't matter, for nothing is said about its code. -/
theorem called : machine.code (0 + BitVec.ofNat 64 0x10000840) 0#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x10000840) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have h := Platform.Linked.initialAt (d := args) (i := 0x100007f0) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x100007f0 by decide +kernel) ▸ h
theorem stack : StackGiven 528 machine start := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x100007f0#64 writable 7664 528 (by decide) (by decide) (by decide +kernel) rfl
/-- The assumed function makes no system call, so nobody asks for the library's memory. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩
/-- Both entries begin at one address, and they are apart by their places. -/
theorem distinct : header.Distinct 0 start := by
  refine .cons ?_ (List.pairwise_singleton _ _)
  intro b mb _ _
  obtain rfl := List.mem_singleton.mp mb
  exact ⟨rfl, rfl, rfl, by decide⟩
theorem example_ : Example header .fixed true none none models (fun _ _ => True) (fun _ _ => 528) 528 (exactly value) := by
  have single : ∀ x : Area, ApartAll [] [x] := by
    intro x i j hi hj lt
    have hj1 : j < 1 := hj
    omega
  refine ⟨0, accessPlan, machine, start, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, nofun, trivial⟩, nofun, ?_, ?_, trivial, by rw [sp]; decide, fun _ => stack, rfl, ?_, nofun, nofun, ?_, nofun, nofun, nofun, ?_, nofun, distinct⟩
  · intro a m _
    have at_ : a.entry = .at_ 0x10000840 := by
      rcases List.mem_cons.mp m with rfl | m
      · rfl
      · cases List.mem_singleton.mp m; rfl
    rw [at_]
    refine ⟨⟨_, called⟩, show (0 + BitVec.ofNat 64 0x10000840 : BitVec 64) ≠ home by decide, ?_⟩
    show ∀ c ∈ [(⟨true, below start 528, 528⟩ : Area)], ∀ i < 4, ¬ bytes c.start c.size (0x10000840#64 + BitVec.ofNat 64 i)
    intro c mc i hi ⟨j, hj, e⟩
    cases List.mem_singleton.mp mc
    have e := congrArg BitVec.toNat e
    rw [show below start 528 = 7664#64 from rfl] at e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e hj
    omega
  · exact ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · exact single _
  · exact single _
  · exact fun _ => ⟨nofun, ⟨nofun, show 0 < 2 ^ 32 by decide, trivial⟩, trivial, trivial, nofun⟩
/-- Each description can be met: a state with `n` in w0. -/
abbrev with0 (n : BitVec 64) : State := @Platform.Linked.state ⟨page, (Vector.replicate 31 0).setIfInBounds 0 n, 0x2000, false, 0#2⟩ mapping 0x10000840#64
theorem possible_one : Says.Possible 512 header.library (.described (says 1)) (model 1) :=
  ⟨0, own, [], machine, with0 1, ⟨rfl, by decide⟩, (owes (p := 0) (show (with0 1).regs.gpr[0].extractLsb' 0 32 = 1#32 by decide +kernel)).1⟩
theorem possible_two : Says.Possible 512 header.library (.described (says 2)) (model 2) :=
  ⟨0, own, [], machine, with0 2, ⟨rfl, by decide⟩, (owes (p := 0) (show (with0 2).regs.gpr[0].extractLsb' 0 32 = 2#32 by decide +kernel)).1⟩
end CertiFFI.Card.Tests.TwoWays.Example

namespace CertiFFI.Card.Tests.TwoWays
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
/-- The certificate for the whole function. `tenfold` is assumed twice: for 1 at its first call, for 2 at its second. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => models) [] [] (fun _ _ => True) (fun _ _ => 528) 528 none (fun _ => exactly value) where
  sound := rfl
  settled := nofun
  fair _ := ⟨⟨fair_one 1, Example.possible_one⟩, ⟨fair_one 2, Example.possible_two⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl <;> cases e <;> intro f mf <;> cases List.mem_singleton.mp mf <;> decide +kernel
    · intro a ma d md
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      rcases ma with rfl | rfl <;> cases List.mem_singleton.mp md
      · exact ⟨code, List.mem_cons_self .., 3, by decide +kernel, by decide +kernel⟩
      · exact ⟨code, List.mem_cons_self .., 5, by decide +kernel, by decide +kernel⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k with
    | 0 => cases h; cases p
    | 1 => cases h; cases p
    | k + 2 => cases h
  works _ := works
/-- The statement once more, for check. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => models) [] [] (fun _ _ => True) (fun _ _ => 528) 528 none (fun _ => exactly value) := result
#print axioms result
end CertiFFI.Card.Tests.TwoWays
end
