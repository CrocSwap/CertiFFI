/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LeaveJump.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformEntry

noncomputable section
namespace CertiFFI.Card.Tests.LeaveJump
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Calls
abbrev home := 0x5000#64
def sites : List Nat := (List.range 5).map (0x100000e0 + 4 * ·) ++ [0x100000b4]
def page (i : Nat) : BitVec 8 :=
  let w := if i < 0x100000e0 then 0xd503201f#32 else listing.words ((i - 0x100000e0) / 4)
  w.extractLsb' (8 * (i % 4)) 8
def mapping := Platform.Linked.mapping sites 0x100000e0
abbrev machine := Platform.Linked.imageEnv page sites home
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel

theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing)
    (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)

/-- The word at halt is present. Its behavior is outside the claim. -/
theorem halt_code : machine.code 0x100000b4#64 0xd503201f#32 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0x100000b4#64)
    (words := fun _ => 0xd503201f#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)

abbrev args (n : BitVec 64) : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 n).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start (n : BitVec 64) : State := @Platform.Linked.state (args n) mapping 0x100000e0#64

theorem x0 (n : BitVec 64) : (start n).regs.gpr[0] = n := by
  change (((Vector.replicate 31 (0#64)).setIfInBounds 0 n).setIfInBounds 30 home)[0] = n
  simp
theorem link (n : BitVec 64) : (start n).regs.gpr[30] = machine.ret := by
  change (((Vector.replicate 31 (0#64)).setIfInBounds 0 n).setIfInBounds 30 home)[30] = home
  simp
theorem entered (n : BitVec 64) : At machine (Layout.pc code.pc code.text 0) (start n) := by
  exact Platform.Linked.initialAt (d := args n) (i := 0x100000e0) rfl checked (by decide +kernel)

def own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False,
                    comes := fun _ _ _ _ => False, whole := fun _ => False }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩

theorem witness (n : BitVec 64) (full : Bool) (e : Option (Fin header.exits.length))
    (outcome : (value (header.seen (start n)) held).Is e) :
    Example header .fixed full none e () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) := by
  refine ⟨0, accessPlan, machine, start n, own, (), held, ⟨rfl, by decide⟩,
    loaded fn_code, Platform.Linked.safe checked, Platform.Linked.det checked, entered n,
    by decide, link n, ⟨[], _, fun _ => rfl, rfl, outcome⟩, nofun, nofun, ?_, trivial,
    nofun, nofun, ?_, trivial, ?_, fun h => absurd rfl h, rfl, ?_, nofun, nofun,
    ?_, nofun, nofun, nofun, ?_, nofun, List.nodup_nil⟩
  · intro a ha
    cases List.mem_singleton.mp ha
    exact ⟨_, halt_code⟩
  · refine ⟨nofun, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    intro w hw
    cases List.mem_singleton.mp hw
    exact .inl rfl
  · show (0x2000#64).toNat % 16 = 0
    decide
  · intro i j _ hj lt
    have : j < 1 := hj
    omega
  · intro i j _ hj lt
    have : j < 1 := hj
    omega
  · intro _
    exact ⟨nofun, ⟨nofun, by show 0 < 2^32; decide, trivial⟩, trivial, trivial, nofun⟩

theorem four : value (header.seen (start 4)) held =
    .returns ⟨5#64, (), ⟨(), (), (), (), (), ()⟩, []⟩ := by rfl
theorem ten : value (header.seen (start 10)) held =
    .leaves ⟨0, by decide⟩ 10#64 ⟨(), (), (), (), (), ()⟩ := by rfl

theorem returns : Example header .fixed true none none () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  witness 4 true none (by rw [four]; trivial)
theorem leaves : Example header .fixed false none (some ⟨0, by decide⟩) () (fun _ _ => True) (fun _ _ => 0) 0 (exactly value) :=
  witness 10 false _ (by rw [ten]; rfl)
end Calls

theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] []
    (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) where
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
  returns := ⟨(), Calls.returns⟩
  leaves i := by
    have eq : i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [eq]
    exact ⟨(), Calls.leaves⟩
  pointers k a h := by cases k <;> cases h
  works _ := works

/-- `check` asks for the example under this name. The certificate itself holds one call for each end. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] []
    (fun _ _ => True) (fun _ _ => 0) 0 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.LeaveJump
end
