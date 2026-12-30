/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.down.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
/-! One call of `down` in which all premises hold together: the file loaded at 0x80000000, x0 = 100, the 1600 bytes of stack below 0x2000. The answer is 5050. And the whole certificate. -/
noncomputable section
namespace OpenDoor.down.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open Platform.Linked
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Linux has moved the file by this much. -/
abbrev base : BitVec 64 := 0x80000000#64

def addresses := (List.range 8).map fun i => 0x80000818 + i*4
def program (p : Nat) : BitVec 8 :=
  let off := p - 0x80000818
  if 0x80000818 ≤ p ∧ off < 32 then
    (listing.words (off / 4)).extractLsb' ((off % 4)*8) 8
  else 0

def pages := mappingFor addresses 0x100000000 [1]
abbrev target := 0x6000#64
abbrev env := outputEnv program addresses target 6592 1600
abbrev input : CertiFFI.Card.Rules.Release.Export.SynCore.Input :=
  ⟨program, ((Vector.replicate 31 0).setIfInBounds 30 target).setIfInBounds 0 100,
    8192, false, 0#2⟩
abbrev first : State := @Platform.Linked.state input pages 0x80000818#64

theorem validImage : valid pages program addresses target = true := by decide +kernel

theorem safety : env.Safe := by
  apply outputSafe validImage (by decide)
  intro i hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  right
  omega

theorem installed : Layout.Placed (accessPlan base) env (code base).pc listing width := by
  refine OpenDoor.down.loaded (base := base) (by decide) (by decide) ?_
  exact links (bytes := program) (sites := addresses) (ret := target)
    (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count)
    (by decide +kernel)

theorem ready : At env (Layout.pc (code base).pc listing 0) first :=
  initialAt (d := input) (sites := addresses) (i := 0x80000818) rfl validImage (by decide +kernel)

theorem grant : StackGiven 1600 env first := by
  have space : pages.outputOK 4096 4096 = true :=
    Mapping.output_of_pages (by decide +kernel)
  have sp : first.regs.SP_EL0 = 8192#64 := rfl
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact byteBudget (d := input) (bytes := program) (sites := addresses) (ret := target)
    0x80000818#64 space 6592 1600 (by decide) (by decide) (by decide +kernel) sp

def unused : Own where
  bytes _ _ := False
  errno := 0
  given _ _ _ := False
  comes _ _ _ _ := False
  whole _ := False

def empty : header.Held := ⟨(),(),(),(),(),(),()⟩

theorem supplied : header.given base env first unused () empty := by
  refine ⟨nofun,nofun,trivial,trivial,?_,trivial,trivial,trivial,trivial,trivial,trivial,trivial⟩
  intro w hw
  have eq : w = ⟨0,0,64,[(0,100)]⟩ := List.mem_singleton.mp hw
  subst w
  exact Or.inr ⟨(0,100),List.mem_cons_self ..,Nat.zero_le _,show 100 ≤ 100 by decide⟩

theorem apart (x : Memory.Area) : ApartAll [] [x] := by
  intro i j hi hj lt
  have : j < 1 := hj
  omega

theorem example_ : Joint.Example header .anywhere true none none () (fun _ _ => True) stack 1600
    (exactly value) := by
  refine ⟨base,accessPlan base,env,first,unused,(),empty,⟨by decide,by decide⟩,installed,safety,
    Platform.Linked.det validImage,ready,show target.toNat < 2^55 by decide,rfl,
    ⟨[],value (header.seen first) empty,fun _ => rfl,rfl,trivial⟩,
    nofun,nofun,nofun,trivial,nofun,nofun,supplied,trivial,?_,fun _ => grant,rfl,
    apart _,fun _ => ⟨by decide +kernel,by decide +kernel⟩,nofun,apart _,nofun,nofun,nofun,?_,nofun,?_⟩
  · show (8192#64).toNat % 16 = 0
    decide
  · intro _
    exact ⟨nofun,⟨nofun,by decide,trivial⟩,trivial,trivial,nofun⟩
  · exact List.Pairwise.nil

end OpenDoor.down.Example

namespace OpenDoor.down
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option maxRecDepth 20000
/-- The certificate for the whole function. No function is assumed. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back
    (fun _ => ()) [] [] (fun _ _ => True) stack 1600 none (fun _ => exactly value) where
  sound := sound
  settled := nofun
  fair _ := trivial
  outside _ _ _ := ⟨⟨nofun,nofun⟩,nofun,nofun⟩
  aligned _ _ _ := (by decide +kernel : alignedIn header.coded header.arrays (code 0) [] = true)
  byArguments := rfl
  dataAligned := rfl
  bounded base E s own h m given _ := limit base E s own h m given
  told := rfl
  shiftsTold := rfl
  returns := ⟨(),Example.example_⟩
  leaves i := Fin.elim0 i
  pointers k a hk := by cases hk
  works _ base _ _ := works base
/-- The joint claim holds an example call itself: `returns`. -/
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back
    (fun _ => ()) [] [] (fun _ _ => True) stack 1600 none (fun _ => exactly value) := result
end OpenDoor.down
end
