import OpenDoor.bytesum.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
import CertiFFI.Card.Entry.CallSafety.KnownCall

/-! The certificate of `bytesum`, with one start state that meets every condition: load address 0x10000000, x = 0x0807060504030201, SP = 8192.
The guard stands at 0x20000100, in another file, and holds 0x1122334455667788. -/
noncomputable section
namespace OpenDoor.bytesum.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open OpenDoor.bytesum
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

abbrev base : BitVec 64 := 0x10000000#64
abbrev guard : BitVec 64 := 0x20000100#64
abbrev v : BitVec 64 := 0x1122334455667788#64
/-- Byte `j` of a list of 32-bit words. -/
def byteOf (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
/-- Memory: the code at its address, the slot with the address of the guard, the guard, 0 elsewhere. The stack needs no contents. -/
def page (i : Nat) : BitVec 8 :=
  if 0x10000860 ≤ i ∧ i < 0x100008ec then byteOf ((List.range 35).map Steps.bytesum.listing.words) (i - 0x10000860) else
  if 0x1001ffe8 ≤ i ∧ i < 0x1001fff0 then byteOf [0x20000100, 0] (i - 0x1001ffe8) else
  if 0x20000100 ≤ i ∧ i < 0x20000108 then byteOf [0x55667788, 0x11223344] (i - 0x20000100) else 0
def sites : List Nat := (List.range 35).map (0x10000860 + 4 * ·)
/-- Page 1, that is 4096 to 8191, may be written, and the page of the guard, too. -/
def mapping := Platform.Linked.mappingFor sites 0x1001ffe8 [1, 0x20000]
abbrev back : BitVec 64 := 0x3000#64
/-- The function may write the 32 bytes from 8160 on and nothing else. -/
abbrev machine := Platform.Linked.outputEnv page sites back 8160 32
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x0807060504030201).setIfInBounds 30 back, 0x2000, false, 2#2⟩
abbrev start := @Platform.Linked.state args mapping 0x10000860#64

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 8160 32 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have apart : (sites.all fun i => decide (i + 4 ≤ 8160 ∨ 8160 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using apart
theorem placed : Claim.Loaded (accessPlan base) machine [code base] :=
  OpenDoor.bytesum.loaded (by decide) (by decide)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing)
      (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) start := by
  have entry : Layout.pc (code base).pc (code base).text 0 = 0x10000860#64 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x10000860) rfl checked (by decide +kernel)
theorem grant : StackGiven 32 machine start :=
  ⟨Platform.Linked.byteBudget (d := args) 0x10000860#64 writable 8160 32 (by decide) (by decide) (by decide +kernel) rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

abbrev data : List Constant := guardedData base slot guard v []
theorem file_ : FileData start 0 data := by
  refine Platform.Linked.fileDataPages_at (d := args) mapping 0x10000860#64 0 data rfl (by decide +kernel) (by decide) (by decide +kernel) ?_
  have one : ∀ k : Fin 8, page (0x1001ffe8 + k.val) = (bytes8 guard)[k.val]'k.isLt := by decide +kernel
  have two : ∀ k : Fin 8, page (0x20000100 + k.val) = (bytes8 v)[k.val]'k.isLt := by decide +kernel
  intro c hc j hj
  rcases List.mem_cons.mp hc with rfl | hc
  · exact one ⟨j, hj⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact two ⟨j, hj⟩
  exact nomatch hc

theorem apart_of {s : State} (sp : s.regs.SP_EL0 = 0x2000#64) :
    ApartAll [] [⟨true, below s 32, 32⟩, ⟨false, base + BitVec.ofNat 64 slot, 8⟩, ⟨false, guard, 8⟩] := by
  rw [below, sp]
  exact Platform.Linked.apart_known (by decide +kernel)

theorem satisfiable : SatisfiableGuarded false slot [] code (fun _ => []) [] [] [] [] (fun _ _ _ => True) (fun _ _ _ => 32) 32 := by
  refine ⟨base, guard, v, ⟨by decide, by decide⟩, by decide, ?_, ?_, accessPlan base, machine, start, (), (), placed, safe, Platform.Linked.det checked, entered,
    by show back.toNat < 2^55; decide, by exact Vector.getElem_setIfInBounds_self (by decide), file_, nofun, trivial, trivial,
    ⟨⟨nofun, trivial⟩, by decide, ?_⟩, by decide +kernel, fun _ => grant, rfl, nofun, ?_, ?_, ⟨nofun, by decide, trivial⟩, nofun⟩
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    unfold Versions.Apart; decide +kernel
  · intro c hc f hf
    obtain rfl := List.mem_singleton.mp hf
    rcases List.mem_cons.mp hc with rfl | hc
    · right; decide +kernel
    obtain rfl := List.mem_singleton.mp hc
    right; decide +kernel
  · show (1 + 0 + 1) * (32 + 0 + 8) + (0 + 0 + 3) * ((4 * 35 + 0) + 0 + 8) ≤ most
    decide
  · exact apart_of rfl
  · exact apart_of rfl

end OpenDoor.bytesum.Example

namespace OpenDoor.bytesum
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk
set_option maxRecDepth 16000
/-- EVERYTHING TOGETHER: `bytesum`, compiled by Ubuntu's gcc with `-O2` and nothing else, in a file that Linux may load at any address. -/
theorem result : CertifiedGuarded false slot [] code (fun _ => []) [] [] [] [] false 4 (.bits 0 0 64) [] [] []
    (fun _ _ _ => True) (fun _ _ _ => 32) 32 (some fun _ _ _ => 118) (fun x _ _ => (model (x 0), (), ())) where
  sound := by decide +kernel
  byArguments := by decide +kernel
  guardedSound := by decide +kernel
  outsideCode := fun base at_ => by
    refine outsideCode_moved (address := 0x860) (by decide +kernel) at_.2 rfl
      (show Layout.movable 0x860 listing = true by decide +kernel) (show outsideInFile [⟨slot, bytes8 0⟩] [(0x860, 35)] = true by decide +kernel)
  aligned := fun base => by rw [OpenDoor.bytesum.aligned base]; rfl
  dataAligned := rfl
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := rfl
  satisfiable := Example.satisfiable
  works := works

/-- The example call: the start state above meets every condition. -/
theorem Example.runs : SatisfiableGuarded false slot [] code (fun _ => []) [] [] [] [] (fun _ _ _ => True) (fun _ _ _ => 32) 32 := result.satisfiable

end OpenDoor.bytesum
end
