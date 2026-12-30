/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.bytesum.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
import CertiFFI.Card.Entry.CallSafety.JointOfGuarded

/-! The joint claim for `bytesum` in a program with FIXED addresses: the header names the place that holds the address of the stack guard. The proof is the one of the handbook (`guarded`); this file only turns its claim.
The example call: x = 0x0807060504030201, SP = 8192, and the guard holds 0x1122334455667788. The result is 36. -/
noncomputable section
namespace OpenDoor.bytesum.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open OpenDoor.bytesum OpenDoor.bytesum.Steps.bytesum
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- The place that holds the address of the guard, and that address, both from the program file. -/
abbrev slotAt : Nat := 0x1008fc58
abbrev guard : BitVec 64 := 0x1008dd50#64
abbrev v : BitVec 64 := 0x1122334455667788#64
/-- Byte `j` of a list of 32-bit words. -/
def byteOf (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def first : Nat := 268437488
/-- Memory: the code at its address, the place with the address of the guard, the guard, 0 elsewhere. The stack needs no contents. -/
def page (i : Nat) : BitVec 8 :=
  if first ≤ i ∧ i < first + 140 then byteOf ((List.range 35).map listing.words) (i - first) else
  if slotAt ≤ i ∧ i < slotAt + 8 then byteOf [0x1008dd50, 0] (i - slotAt) else
  if 0x1008dd50 ≤ i ∧ i < 0x1008dd58 then byteOf [0x55667788, 0x11223344] (i - 0x1008dd50) else 0
def sites : List Nat := (List.range 35).map (first + 4 * ·)
/-- Page 1, that is 4096 to 8191, may be written, and the page of the guard, too. -/
def mapping := Platform.Linked.mappingFor sites slotAt [1, 0x1008d]
abbrev back : BitVec 64 := 0x3000#64
/-- The function may write the 32 bytes from 8160 on and nothing else. -/
abbrev machine := Platform.Linked.outputEnv page sites back 8160 32
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x0807060504030201).setIfInBounds 30 back, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 268437488#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 8160 32 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have apart : (sites.all fun i => decide (i + 4 ≤ 8160 ∨ 8160 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using apart
theorem placed : Claim.Loaded accessPlan machine [code] :=
  loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))
theorem entered : At machine (site image 0) start :=
  Platform.Linked.initialAt (d := args) (m := mapping) (i := 268437488) rfl checked (by decide +kernel)
theorem grant : StackGiven 32 machine start :=
  ⟨Platform.Linked.byteBudget (d := args) 268437488#64 writable 8160 32 (by decide) (by decide) (by decide +kernel) rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

abbrev data : List Constant := guardedData 0 slotAt guard v []
theorem file_ : FileData start 0 data := by
  refine Platform.Linked.fileDataPages_at (d := args) mapping 268437488#64 0 data rfl (by decide +kernel) (by decide) (by decide +kernel) ?_
  have one : ∀ k : Fin 8, page (slotAt + k.val) = (bytes8 guard)[k.val]'k.isLt := by decide +kernel
  have two : ∀ k : Fin 8, page (0x1008dd50 + k.val) = (bytes8 v)[k.val]'k.isLt := by decide +kernel
  intro c hc j hj
  rcases List.mem_cons.mp hc with rfl | hc
  · exact one ⟨j, hj⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact two ⟨j, hj⟩
  exact nomatch hc

/-- Number in x0, result in x0; x4 to x30 as before; `guard`: the place that holds the address of the stack guard. -/
abbrev H : Header := guardHeader false slotAt [] (fun _ => code) (fun _ => []) [] [] [] [] false 4 (.bits 0 0 64) []
abbrev value : H.Seen → H.Held → End H → Prop := exactly (guardEnd fun x _ _ => (model (x 0), (), ()))

theorem outsideCode : OutsideCode 0 data [code] := by
  intro c hc f hf
  obtain rfl := List.mem_singleton.mp hf
  rcases List.mem_cons.mp hc with rfl | hc
  · right; decide +kernel
  obtain rfl := List.mem_singleton.mp hc
  right; decide +kernel

/-- The place that holds the address shares no byte with the code. -/
theorem slotOutside : OutsideCode 0 [⟨slotAt, bytes8 0⟩] [code] := by
  intro c hc f hf
  obtain rfl := List.mem_singleton.mp hf
  obtain rfl := List.mem_singleton.mp hc
  right; decide +kernel

theorem returns : Claim.Joint.Example H .fixed true none none () (fun _ _ => True) (fun _ _ => 32) 32 value := by
  refine ⟨0, accessPlan, machine, start, Own.none, (guard, v), ⟨(), (), (), (), (), (), ()⟩, ⟨by decide, by decide⟩, placed, safe, Platform.Linked.det checked, entered,
    by show back.toNat < 2^55; decide, by exact Vector.getElem_setIfInBounds_self (by decide), ⟨[], _, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, trivial, nofun, nofun,
    ⟨nofun, nofun, ⟨by decide, file_⟩, trivial, nofun, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, by decide +kernel, fun _ => grant, rfl, ?_, nofun, outsideCode, ?_,
    nofun, nofun, nofun, fun _ => ⟨nofun, ⟨nofun, by decide, trivial⟩, trivial, trivial, nofun⟩, nofun, .nil⟩
  · change ApartAll [] [⟨true, below start 32, 32⟩, ⟨false, 0 + BitVec.ofNat 64 slotAt, 8⟩, ⟨false, guard, 8⟩]
    rw [below, show start.regs.SP_EL0 = 0x2000#64 from rfl]
    exact Platform.Linked.apart_known (by decide +kernel)
  · change ApartAll [] [⟨true, below start 32, 32⟩, ⟨true, 0 + BitVec.ofNat 64 slotAt, 8⟩, ⟨true, guard, 8⟩]
    rw [below, show start.regs.SP_EL0 = 0x2000#64 from rfl]
    exact Platform.Linked.apart_known (by decide +kernel)
end OpenDoor.bytesum.Example

namespace OpenDoor.bytesum
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint CertiFFI.Card.Walk
open Example (H slotAt value)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- The finished proof, in the words of the joint claim. -/
theorem works : WorksJoint H () 0 (fun _ _ => True) (fun _ _ => 32) (some fun _ _ => 118) value := by
  have at_ : (0 : BitVec 64) + BitVec.ofNat 64 slotAt = slot := by decide +kernel
  have g : WorksGuarded false slotAt 0 [] code [] [] [] [] [] false 4 (.bits 0 0 64) [] (fun _ _ _ => True) (fun _ _ _ => 32) (some fun _ _ _ => 118) (fun x _ _ => (model (x 0), (), ())) :=
    WorksGuarded.ofGuarded (steps := fun _ => 118) (value := fun x => model (x 0)) (.inl rfl) (by decide) (by rw [at_]; exact guarded)
  exact ofGuarded (code := fun _ => code) (reaches := fun _ => []) g

/-- EVERYTHING TOGETHER: `bytesum`, compiled with a stack guard and linked with -static -no-pie. -/
theorem result : CertifiedJoint H (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 32) 32 (some fun _ _ => 118) (fun _ => value) where
  sound := by decide +kernel
  settled := nofun
  fair := fun _ => trivial
  outside := ⟨⟨Example.slotOutside, nofun⟩, nofun, nofun⟩
  aligned := by
    change alignedIn H.coded H.arrays (H.code 0) (H.reaches 0) = true
    decide +kernel
  byArguments := rfl
  dataAligned := rfl
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  returns := ⟨(), Example.returns⟩
  leaves := nofun
  pointers := nofun
  works := fun _ => works

/-- The example call: the start state above meets every condition. -/
theorem Example.runs : CertifiedJoint H (Choice := Unit) .fixed .back (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 32) 32 (some fun _ _ => 118) (fun _ => value) := result
end OpenDoor.bytesum
end
