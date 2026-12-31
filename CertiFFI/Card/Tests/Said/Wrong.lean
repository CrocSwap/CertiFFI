/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.Said.Cases

noncomputable section
namespace CertiFFI.Card.Tests.Said
open CertiFFI.Card.Entry.CallSafety.Said CertiFFI.Card.Entry.CallSafety.Said.Listed CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export KitMem
open Claim (arg memory)
open Claim.Joint (Own Described)
open IsaWitness.Std (State)

-- A hole anywhere in the input array, even just its terminator, refutes Finds.
theorem unreadable {x : State} (i : Nat) (hi : i < 2)
    (bad : ¬ (snap env owner [] x).readable (addr ((arg 64 x 2).toNat + i))) :
    ¬ ∃ y, d.Finds 0 owner [] env x y := by
  rintro ⟨y,F⟩
  have R := (textGiven F txtA).1
  apply bad
  exact read_byte R (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _)

-- Same mapped bytes, first byte still writable. Remove the second from Env.writes.
def narrow := multiOutputEnv inp.pageByte [] 72 [(32,1)]
theorem noLastWrite : ¬ (snap narrow owner [] v).writable 33 := by
  intro W
  obtain ⟨y,⟨w,hw,lo,hi⟩,tag⟩ := W.inW (33#64) ⟨0,by decide,rfl⟩
  obtain rfl := List.mem_singleton.mp hw
  change y.toNat < 32 + 1 at hi
  have eq := (tagEq_iff_of_lt (by decide : (33#64).toNat < 2^56) (by omega)).mp tag
  rw [← eq] at hi
  exact (by decide : ¬ (33#64).toNat < 32+1) hi

theorem denied : (snap narrow owner [] v).readable 33 ∧
    ¬ ∃ y, d.Finds 0 owner [] narrow v y := by
  refine ⟨read_byte (a:=33) rd (by decide) (by decide),?_⟩
  rintro ⟨y,F⟩
  obtain ⟨_,B⟩ := givenBlock F present (b:=b) List.mem_cons_self
  exact noLastWrite ((B.write (show Claim.Memory.Use.update ≠ .read by decide)).sub 1 1 (by decide))

def shortened : Description := [block b,coded d c]
theorem omission : ¬ (shortened.length = d.blocks.length + d.arrays.length +
    d.coded.length + d.vars.length + (if d.errno then 1 else 0)) := by decide
theorem truncated : ¬ pieces 0 owner d = some shortened := fun e => omission (complete e)

-- The NULL box has no readable pointer at zero. Its array has length zero.
def box : Claim.Memory.Block := ⟨.reg 0,16,8,[⟨0,8,2,[]⟩],.read,true,false⟩
def arr : Claim.Memory.ArrayArg := ⟨1,.stored (.reg 0) 0,.stored (.reg 0) 8 8,.read⟩
def opt : Described where
  blocks := [box]
  arrays := [arr]
  answer := .void
  allowed _ _ := True
def absent : Input opt := ⟨(none,()),([],()),(),(),(),(),()⟩
def zero : State := { (default : State) with regs :=
  { (default : State).regs with gpr := Vector.replicate 31 0 } }
def z := snap env owner [] zero
def zd := emit 0 owner opt
theorem noByte : ¬ z.readable (addr 0) := by
  have h : (memory zero 0).isSome = false := by decide +kernel
  exact fun r => Bool.noConfusion (h.symm.trans r.1)

theorem boxFinds : opt.Finds 0 owner [] env zero absent := by
  refine ⟨⟨show arg 64 zero 0 = 0 by rfl,trivial⟩,⟨?_,trivial⟩,trivial,trivial,trivial,trivial⟩
  change Claim.Memory.ArrayGiven arr env zero []
  exact ⟨rfl,show 0 + 1*0 ≤ 2^55 by decide,rfl,fun _ =>
    ⟨⟨⟨by decide,fun i h => False.elim (Nat.not_lt_zero i h)⟩,
    fun i h => False.elim (Nat.not_lt_zero i h)⟩,
    fun i h => False.elim (Nat.not_lt_zero i h)⟩,fun h => False.elim (h rfl)⟩

theorem boxPieces : pieces 0 owner opt = some zd := by
  have S : Supported opt := by
    refine ⟨rfl,?_,?_,fun _ h => False.elim (List.not_mem_nil h)⟩
    · intro w hw
      obtain rfl := List.mem_singleton.mp (show w ∈ [box] from hw)
      exact .reg (by decide)
    · intro w hw
      obtain rfl := List.mem_singleton.mp (show w ∈ [arr] from hw)
      exact ⟨.load (.reg (by decide)) ⟨box,List.mem_cons_self,rfl,by decide,Or.inl rfl⟩,
        .reg (by decide),⟨box,List.mem_cons_self,rfl,by decide,Or.inl rfl⟩⟩
  unfold pieces
  rw [ite_eq_left S]
  rfl

theorem nullFailure (g : Bool) : ¬ S1_as (reading g) (only z) zd := by
  intro good
  have R := (good z rfl (array arr) (List.mem_cons_of_mem _ List.mem_cons_self)).2.1 rfl 0
  exact noByte (R (Or.inl (Or.inr ⟨Nat.le_refl 0,show 0 < (0:Nat)+8 by decide⟩))).2

theorem nullExample : opt.Finds 0 owner [] env zero absent ∧
    ¬ NothingMissing opt zero ∧ ¬ S1 (only z) zd ∧
    ¬ S1_as {guardFieldBase:=true} (only z) zd :=
  ⟨boxFinds,fun N => N box List.mem_cons_self rfl (show arg 64 zero 0 = 0 by rfl),
    nullFailure false,nullFailure true⟩

end CertiFFI.Card.Tests.Said
