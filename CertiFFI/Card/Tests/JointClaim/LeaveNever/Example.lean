/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LeaveNever.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! Calls of `stop` in which all premises hold together: 6 goes to `leave` with 3, and 7 goes to `die` with 107. And the whole certificate. -/

noncomputable section
namespace CertiFFI.Card.Tests.LeaveNever.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev home : BitVec 64 := 0x5000#64
def wordByte (w : BitVec 32) (j : Nat) : BitVec 8 := w.extractLsb' (8 * (j % 4)) 8
/-- The code of `stop`. At the two exits stands a jump to itself: any instruction would do. -/
def page (i : Nat) : BitVec 8 :=
  if 0x10000120 ≤ i ∧ i < 0x1000013c then wordByte (listing.words ((i - 0x10000120) / 4)) i
  else if 0x10000110 ≤ i ∧ i < 0x10000118 then wordByte 0x14000000 i else 0
def sites : List Nat := (List.range 7).map (0x10000120 + 4 * ·) ++ [0x10000110, 0x10000114]
def mapping := Platform.Linked.mappingFor sites 0x10000120 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 8176 16

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 8176 ∨ 8176 + 16 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
theorem stands (i : Nat) (h : i < 2) : machine.code (0x10000110 + 4 * BitVec.ofNat 64 i) 0x14000000 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun i => 0x10000110 + 4 * BitVec.ofNat 64 i) (words := fun _ => 0x14000000) (count := 2) (ret := home) (by decide +kernel) i h

theorem exits : ∀ e ∈ header.exits, ∃ w, machine.code (e.start 0) w := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨_, stands 1 (by decide)⟩
  · cases List.mem_singleton.mp he
    exact ⟨_, stands 0 (by decide)⟩

def own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := fun _ => False }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩

variable (n : BitVec 64)
abbrev input : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 n).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state (input n) mapping 0x10000120#64
theorem x0 : (start n).regs.gpr[0] = n := by
  change (((Vector.replicate 31 0).setIfInBounds 0 n).setIfInBounds 30 home)[0] = n
  simp
theorem lr : (start n).regs.gpr[30] = machine.ret := by
  change (((Vector.replicate 31 0).setIfInBounds 0 n).setIfInBounds 30 home)[30] = home
  simp
theorem sp : (start n).regs.SP_EL0 = 0x2000#64 := rfl

theorem entered : At machine (Layout.pc code.pc code.text 0) (start n) := by
  have h := Platform.Linked.initialAt (d := input n) (i := 0x10000120) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x10000120 by decide +kernel) ▸ h
theorem stack : StackGiven 16 machine (start n) := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := input n) (bytes := page) (sites := sites) (ret := home) 0x10000120#64 writable 8176 16 (by decide) (by decide) (by decide +kernel) rfl
theorem given : header.given 0 machine (start n) own () held :=
  ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem apart : ApartAll [] [⟨true, below (start n) 16, 16⟩] := by
  intro i j hi hj lt
  have : j < 1 := hj
  omega

theorem witness (full : Bool) (ends : Option (Fin header.exits.length)) (h : (goes n).Is ends) :
    Joint.Example header .fixed full none ends () (fun _ _ => True) (fun _ _ => 16) 16 (exactly value) := by
  refine ⟨0, accessPlan, machine, start n, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe,
    Platform.Linked.det checked, entered n, by decide, lr n, ⟨[], goes n, fun _ => rfl, ?_, h⟩,
    nofun, nofun, exits, trivial, nofun, nofun, given n, trivial, by rw [sp]; decide,
    fun _ => stack n, rfl, apart n, nofun, nofun, apart n, nofun, nofun, nofun, ?_, nofun, .nil⟩
  · change goes n = goes (start n).regs.gpr[0]
    rw [x0]
  · exact fun _ => ⟨nofun, ⟨nofun, by show (0 : Nat) < 2^32; decide, by simp [Long]⟩, trivial, trivial, nofun⟩

theorem six : goes 6 = .leaves ⟨1, by decide⟩ 3#64 ⟨(), (), (), (), (), ()⟩ := rfl
theorem seven : goes 7 = .leaves ⟨0, by decide⟩ 107#64 ⟨(), (), (), (), (), ()⟩ := rfl
end CertiFFI.Card.Tests.LeaveNever.Example

namespace CertiFFI.Card.Tests.LeaveNever
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000

/-- The certificate for `stop`. `.never`: no call that the statement covers comes back. -/
theorem result : CertifiedJoint header (Choice := Unit) .fixed .never (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) where
  sound := by decide +kernel
  settled := nofun
  fair _ := trivial
  outside := ⟨⟨nofun, nofun⟩, nofun, nofun⟩
  aligned := by
    show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true
    decide +kernel
  byArguments := rfl
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := by
    refine ⟨?_, (), ⟨1, by decide⟩, Example.witness 6 true _ (by rw [Example.six]; exact rfl)⟩
    intro _ x _ e _ eq
    change e = goes (x.x 0) at eq
    rw [eq, goes]
    split <;> exact id
  leaves i := by
    match i with
    | ⟨0, _⟩ => exact ⟨(), Example.witness 7 false _ (by rw [Example.seven]; exact rfl)⟩
    | ⟨1, _⟩ => exact ⟨(), Example.witness 6 false _ (by rw [Example.six]; exact rfl)⟩
  pointers k a h := by cases k <;> cases h
  works _ := works

/-- The certificate holds a call for each exit itself. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .never (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 16) 16 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.LeaveNever
end
