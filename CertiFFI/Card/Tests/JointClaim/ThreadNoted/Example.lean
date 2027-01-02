/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.ThreadNoted.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformThread
/-! A call in a model machine. The thread register and the stack pointer hold 0x100001000; `depth` stands 16 bytes behind it and holds 41, the stack lies below. -/
noncomputable section
namespace CertiFFI.Card.Tests.ThreadNoted.Calls
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Tests.ThreadNoted.Steps.noted
open Platform.Linked
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
abbrev home : BitVec 64 := 0x5000#64
abbrev tls : BitVec 64 := 0x100001000#64
abbrev depthAt : Nat := 0x100001010
/-- 528 bytes of stack, 16 bytes of the C library, `depth`. All of them may be written. -/
abbrev low : Nat := 0x100000df0
def page (i : Nat) : BitVec 8 :=
  if 0x400150 ≤ i ∧ i < 0x40017c then (listing.words ((i - 0x400150) / 4)).extractLsb' (8 * ((i - 0x400150) % 4)) 8 else
  if depthAt ≤ i ∧ i < depthAt + 4 then (41#32).extractLsb' (8 * (i - depthAt)) 8 else 0
def sites : List Nat := (List.range 11).map (0x400150 + 4 * ·) ++ [0x4001c0]
def pages : Mapping := mappingFor sites depthAt [0x100000, 0x100001]
abbrev machine : Env := outputEnv page sites home low 548
abbrev args : SynCore.Input := ⟨page, (Vector.replicate 31 0).setIfInBounds 30 home, 0x100001000, false, 0#2⟩
abbrev first : State := @Platform.Linked.Tls.state args tls pages 0x400150#64
theorem ok : valid pages page sites home = true := by decide +kernel
theorem window : pages.outputOK low 548 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply outputSafe ok (by decide)
  have out : (sites.all fun i => decide (i + 4 ≤ low ∨ low + 548 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using out
theorem sp : first.regs.SP_EL0 = 0x100001000#64 := rfl
theorem entered : At machine (Layout.pc code.pc code.text 0) first := by
  rw [show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x400150 by decide +kernel]
  exact Tls.initialAt (d := args) (tls := tls) (m := pages) (i := 0x400150) rfl ok (by decide +kernel)
theorem fn_code : ∀ i < listing.count, machine.code (site image i) (listing.words i) :=
  links (bytes := page) (sites := sites) (pc := site image) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel)
/-- An instruction stands at the start of `note`. Which one doesn't matter, for nothing is said about its code. -/
theorem called : machine.code (0 + BitVec.ofNat 64 0x4001c0) 0#32 :=
  links (bytes := page) (sites := sites) (pc := fun _ => 0 + BitVec.ofNat 64 0x4001c0) (words := fun _ => 0#32) (count := 1) (ret := home) (by decide +kernel) 0 (by decide)
theorem writable : Access.WriteGrant machine first (BitVec.ofNat 64 depthAt) 4 := by
  have all := Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x400150#64 window depthAt 4 (by decide) (by decide)
  refine Tls.writeGrant (d := args) ⟨⟨all.access.low, all.normal⟩, fun j hj => ?_, all.inW⟩
  rw [← BitVec.ofNat_add]
  exact (Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := home) 0x400150#64 window (depthAt + j) 1 (by unfold low depthAt; omega) (by unfold low depthAt; omega)).access
theorem stack : StackGiven 528 machine first := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  have b := byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x400150#64 window low 528 (by decide) (by decide) (by decide +kernel) rfl
  -- More bytes than the stack may be written.
  refine Tls.budget (d := args) ⟨⟨b.alignBot, b.alignBits, b.normal, b.w16, b.low, fun q h => ?_⟩, b.byte⟩
  obtain ⟨y, hy, tag⟩ := b.inW q h
  have hy : low ≤ y.toNat ∧ y.toNat < low + 528 := hy
  exact ⟨y, show low ≤ y.toNat ∧ y.toNat < low + 548 by omega, tag⟩
def fields : Contents depth.parts := (#v[41#32], ())
theorem there : depth.base first = BitVec.ofNat 64 depthAt := by
  show ArmFull.Register.TPIDR_EL0.get first.regs + BitVec.ofNat 64 16 = _
  rw [Tls.thread (d := args)]; decide
theorem read : ReadOK first (memory first) (BitVec.ofNat 64 depthAt) 4 41#32 :=
  Tls.readElement (d := args) tls pages 0x400150#64 depthAt 4 41#32 rfl (by decide +kernel) (by decide +kernel)
theorem given : BlockGiven depth machine first fields := by
  have holds0 : Versions.wordView (memory first) (depth.base first + BitVec.ofNat 64 0) 4 41#32 := by
    rw [there, ← BitVec.ofNat_add]
    exact read.bytes
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds0 trivial, valid_free _ (by decide) _⟩, fun _ => by rw [there]; exact writable⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨read.low, read.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, read.bytes j hj⟩⟩
def held : header.Held := ⟨(fields, ()), (), (), (), (), (), ()⟩
/-- `note` makes no system call, so nobody asks for the library's memory. -/
def own : Own := { bytes := fun _ => InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := InFootX 0x1000#64 4 }
/-- The stack and `depth` share no byte. -/
theorem apart (meet : List (Nat × Nat × Meet)) (w : Bool) : ApartAll meet [⟨true, below first 528, 528⟩, ⟨w, depth.base first, 4⟩] := by
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  show Versions.Apart (below first 528) 528 (depth.base first) 4
  rw [there, show below first 528 = BitVec.ofNat 64 low from rfl]
  unfold Versions.Apart
  decide
theorem distinct : header.Distinct 0 first := by
  unfold Header.Distinct; exact List.pairwise_singleton _ _
theorem example_ : Joint.Example header .fixed true none none models (fun _ _ => True) (fun _ _ => 528) 528 (exactly value) := by
  refine ⟨0, accessPlan, machine, first, own, (), held, ⟨rfl, by decide⟩, loaded fn_code, safe, Platform.Linked.det ok, entered, by decide, ?_,
    ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨nofun, trivial⟩, nofun, ?_, ⟨nofun, nofun, trivial, trivial, nofun, ⟨given, trivial⟩, trivial, trivial, trivial, trivial, trivial, ⟨trivial, ?_⟩⟩, trivial, by rw [sp]; decide, fun _ => stack, rfl,
    apart _ _, nofun, nofun, apart _ _, nofun, nofun, nofun, fun _ => ⟨?_, ⟨?_, ?_, ?_⟩, trivial, trivial, nofun⟩, nofun, distinct⟩
  · change ((Vector.replicate 31 (0#64)).setIfInBounds 30 home)[30] = home
    simp
  · intro a m _
    obtain rfl := List.mem_singleton.mp m
    refine ⟨⟨_, called⟩, show (0 + BitVec.ofNat 64 0x4001c0 : BitVec 64) ≠ home by decide, ?_⟩
    show ∀ c ∈ [(⟨true, below first 528, 528⟩ : Area), ⟨true, depth.base first, 4⟩], ∀ i < 4, ¬ bytes c.start c.size (0x4001c0#64 + BitVec.ofNat 64 i)
    intro c mc i hi ⟨j, hj, e⟩
    rcases List.mem_cons.mp mc with rfl | mc
    · have e := congrArg BitVec.toNat e
      rw [show below first 528 = BitVec.ofNat 64 low from rfl] at e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, low] at e hj
      omega
    · obtain rfl := List.mem_singleton.mp mc
      have e := congrArg BitVec.toNat e
      rw [there] at e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, depthAt] at e hj
      omega
  · show CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FgtTpidrOff (IsaWitness.Std.Cycle.seeReset first).regs
    unfold CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FgtTpidrOff
    rw [Tls.reset (d := args)]
    right
    input_decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 0 < 4; decide
  · intro a ha
    cases List.mem_singleton.mp ha
    show 2^32 ≤ (depth.base first).toNat
    rw [there]; decide
  · show 4 + 0 < 2^32; decide
  · simp [Long]
theorem answer41 : value (header.seen first) held = .returns ⟨42#32, (), holding 42#32, []⟩ := rfl
theorem possible : Says.Possible 512 header.library (.described says) model :=
  ⟨0, own, [], machine, first, ⟨rfl, by decide⟩, (owes (own := own) (h := [])).1⟩
end CertiFFI.Card.Tests.ThreadNoted.Calls

namespace CertiFFI.Card.Tests.ThreadNoted
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
theorem result : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => models) [] [] (fun _ _ => True) (fun _ _ => 528) 528 none (fun _ => exactly value) where
  sound := header_sound
  settled := nofun
  fair _ := ⟨⟨fair, Calls.possible⟩, trivial⟩
  outside := by
    refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
    · intro a ma d e
      obtain rfl := List.mem_singleton.mp ma
      cases e
      intro f mf
      cases List.mem_singleton.mp mf
      decide +kernel
    · intro a ma d md
      obtain rfl := List.mem_singleton.mp ma
      cases List.mem_singleton.mp md
      exact ⟨code, List.mem_cons_self .., 2, by decide +kernel, by decide +kernel⟩
  aligned := by show (alignedFor header.arrays (header.code 0) && (header.reaches 0).all Code.aligned) = true; decide +kernel
  byArguments := by decide +kernel
  dataAligned := rfl
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Calls.example_⟩
  leaves i := i.elim0
  pointers k a h p := by
    match k with
    | 0 => cases h; cases p
    | k + 1 => cases h
  works _ := works
/-- `check` asks for the example under this name. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .fixed .back (fun _ => models) [] [] (fun _ _ => True) (fun _ _ => 528) 528 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.ThreadNoted
end
