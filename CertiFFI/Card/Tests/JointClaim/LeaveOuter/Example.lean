/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.LeaveOuter.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages

noncomputable section
namespace CertiFFI.Card.Tests.LeaveOuter
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Calls
abbrev home : BitVec 64 := 0x5000#64
def wordByte (w : BitVec 32) (j : Nat) : BitVec 8 := w.extractLsb' (8 * (j % 4)) 8
def page (i : Nat) : BitVec 8 :=
  if 0x100000f4 ≤ i ∧ i < 0x1000010c then
    wordByte (listing.words ((i - 0x100000f4) / 4)) i
  else if 0x100000c0 ≤ i ∧ i < 0x100000dc then
    wordByte (CertiFFI.Card.Tests.LeaveCall.listing.words ((i - 0x100000c0) / 4)) i
  else if 0x100000b0 ≤ i ∧ i < 0x100000b4 then wordByte 0x14000000 i
  else 0
def sites : List Nat := (List.range 6).map (0x100000f4 + 4 * ·) ++
  (List.range 7).map (0x100000c0 + 4 * ·) ++ [0x100000b0]
def mapping := Platform.Linked.mappingFor sites 0x100000f4 [1]
abbrev machine := Platform.Linked.outputEnv page sites home 8160 32

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true :=
  Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 8160 ∨ 8160 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

theorem fn_code : ∀ i < listing.count, machine.code (Layout.pc code.pc listing i) (listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing)
    (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)

theorem half_code : ∀ i < CertiFFI.Card.Tests.LeaveCall.listing.count, machine.code (Layout.pc CertiFFI.Card.Tests.LeaveCall.code.pc CertiFFI.Card.Tests.LeaveCall.listing i) (CertiFFI.Card.Tests.LeaveCall.listing.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc CertiFFI.Card.Tests.LeaveCall.code.pc CertiFFI.Card.Tests.LeaveCall.listing) (words := CertiFFI.Card.Tests.LeaveCall.listing.words) (count := CertiFFI.Card.Tests.LeaveCall.listing.count) (ret := home) (by decide +kernel)
/-- Two codes: which one a text is, is read off its number of instructions. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 6 then code.pc else CertiFFI.Card.Tests.LeaveCall.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 6 then code.width else CertiFFI.Card.Tests.LeaveCall.code.width
def plan : AccessPlan := Layout.plan place widths [listing, CertiFFI.Card.Tests.LeaveCall.listing]
theorem fits : Layout.fits place [listing, CertiFFI.Card.Tests.LeaveCall.listing] = true := by decide +kernel
theorem loaded : Claim.Loaded plan machine (header.code 0 :: header.reaches 0) :=
  ⟨Layout.placed (base := place) (width := widths) (ts := [listing, CertiFFI.Card.Tests.LeaveCall.listing]) (t := listing) fits (List.Mem.head _) fn_code (by decide +kernel),
   Layout.placed (base := place) (width := widths) (ts := [listing, CertiFFI.Card.Tests.LeaveCall.listing]) (t := CertiFFI.Card.Tests.LeaveCall.listing) fits (List.Mem.tail _ (List.Mem.head _)) half_code (by decide +kernel)⟩

theorem stop : machine.code 0x100000b0 0x14000000 :=
  Platform.Linked.links (bytes := page) (sites := sites) (pc := fun _ => 0x100000b0)
    (words := fun _ => 0x14000000) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)

theorem exits : ∀ e ∈ header.exits, ∃ w, machine.code (e.start 0) w := by
  intro e he
  cases List.mem_singleton.mp he
  exact ⟨_, stop⟩

def own : Own := { bytes := fun _ _ => False, errno := 0, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := fun _ => False }
def held : header.Held := ⟨(), (), (), (), (), (), ()⟩

variable (n : BitVec 64)
abbrev input : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 n).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev start : State := @Platform.Linked.state (input n) mapping 0x100000f4#64
theorem x0 : (start n).regs.gpr[0] = n := by
  change (((Vector.replicate 31 0).setIfInBounds 0 n).setIfInBounds 30 home)[0] = n
  simp
theorem lr : (start n).regs.gpr[30] = machine.ret := by
  change (((Vector.replicate 31 0).setIfInBounds 0 n).setIfInBounds 30 home)[30] = home
  simp
theorem sp : (start n).regs.SP_EL0 = 0x2000#64 := rfl

theorem entered : At machine (Layout.pc code.pc code.text 0) (start n) := by
  have h := Platform.Linked.initialAt (d := input n) (i := 0x100000f4) rfl checked (by decide +kernel)
  exact (show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x100000f4 by decide +kernel) ▸ h

theorem stack : StackGiven 32 machine (start n) := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := input n) (bytes := page) (sites := sites) (ret := home)
    0x100000f4#64 writable 8160 32 (by decide) (by decide) (by decide +kernel) rfl

theorem given : header.given 0 machine (start n) own () held :=
  ⟨nofun, nofun, trivial, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem apart : ApartAll [] [⟨true, below (start n) 32, 32⟩] := by
  intro i j hi hj lt
  have : j < 1 := hj
  omega

theorem witness (full : Bool) (ends : Option (Fin header.exits.length)) (h : (answer n).Is ends) :
    Joint.Example header .fixed full none ends () (fun _ _ => True) (fun _ _ => 32) 32 (exactly value) := by
  refine ⟨0, plan, machine, start n, own, (), held, ⟨rfl, by decide⟩, loaded, safe,
    Platform.Linked.det checked, entered n, by decide, lr n, ⟨[], answer n, fun _ => rfl, ?_, h⟩,
    nofun, nofun, exits, trivial, nofun, nofun, given n, trivial, by rw [sp]; decide,
    fun _ => stack n, rfl, apart n, nofun, nofun, apart n, nofun, nofun, nofun, ?_, nofun,
    by show ([] : List (BitVec 64)).Nodup; decide⟩
  · change answer n = answer (start n).regs.gpr[0]
    rw [x0]
  · exact fun _ => ⟨nofun, ⟨nofun, by show (0 : Nat) < 2^32; decide, by simp [Long]⟩, trivial, trivial, nofun⟩

theorem six : answer 6 = .returns ⟨4#64, (), ⟨(), (), (), (), (), ()⟩, []⟩ := rfl
theorem seven : answer 7 = .leaves ⟨0, by decide⟩ 107#64 ⟨(), (), (), (), (), ()⟩ := rfl
end Calls

theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] []
    (fun _ _ => True) (fun _ _ => 32) 32 none (fun _ => exactly value) where
  sound := rfl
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
  returns := ⟨(), Calls.witness 6 true none (by rw [Calls.six]; trivial)⟩
  leaves i := ⟨(), Calls.witness 7 false (some i) (by rw [Calls.seven]; exact @Subsingleton.elim (Fin 1) _ _ _)⟩
  pointers k a h := by cases k <;> cases h
  works _ := works


namespace Calls

/-- With no assumed functions and no register landings, all pieces are own runs. -/
private theorem joinWay {scope : History → BitVec 64 → Prop} {h h' : History} {u t : State}
    (w : Way1 false plan (fun _ => machine) scope [] [] h u h' t) :
    ∃ k, Run machine k u t := by
  induction w with
  | nil => exact ⟨0, .refl _ _⟩
  | own step _ ih =>
    obtain ⟨k, rest⟩ := ih
    exact ⟨_, step.1.append rest⟩
  | far f _ _ _ _ => simp at f
  | land l _ _ => obtain ⟨_, m, _⟩ := l.there; cases m

/-- Instantiate the universal proof on the linked machine. -/
theorem execute (n : BitVec 64) :
    ∃ k t, Run machine k (start n) t ∧ header.Arrives 0 machine (start n) t (answer n) ∧
      header.Holds 0 (start n) own held 32 (header.allAreas 0 (start n) () 32 held) [] [] t (answer n) := by
  have all := works.2 plan machine (start n) loaded safe
    (Platform.Linked.det checked) (entered n) own () held
    ⟨nofun, trivial, exits, given n, trivial, fun _ => stack n, apart n, nofun, nofun, nofun, nofun⟩
  have sure := all nofun (show home.toNat < 2^55 by decide) (lr n)
  obtain ⟨h, t, way, _, _, e, eq, stopAt, post⟩ := Sure.way sure
  obtain ⟨k, moved⟩ := joinWay way
  change e = answer (start n).regs.gpr[0] at eq
  rw [x0] at eq
  subst e
  exact ⟨k, t, moved, stopAt rfl, post⟩

theorem returnsSix : ∃ k t, Run machine k (start 6) t ∧ t.regs._PC = home ∧ t.regs.gpr[0] = 4 := by
  obtain ⟨k, t, moved, arrived, post⟩ := execute 6
  rw [six] at arrived post
  obtain ⟨g, _, _, snap, _, _, val, _⟩ := post
  exact ⟨k, t, moved, arrived.1, by rw [snap.2.1]; exact val⟩

theorem leavesSeven : ∃ k t, Run machine k (start 7) t ∧ At machine 0x100000b0 t ∧ t.regs.gpr[0] = 107 := by
  obtain ⟨k, t, moved, arrived, post⟩ := execute 7
  rw [seven] at arrived post
  obtain ⟨g, _, _, _, _, snap, _, _, val, _⟩ := post
  exact ⟨k, t, moved, arrived, by rw [snap.2.1]; exact val⟩

end Calls
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => ()) [] []
    (fun _ _ => True) (fun _ _ => 32) 32 none (fun _ => exactly value) := result

end CertiFFI.Card.Tests.LeaveOuter
end
