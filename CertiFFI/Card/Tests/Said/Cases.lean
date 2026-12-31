/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.SaidListed
import CertiFFI.Card.Entry.CallSafety.PlatformVars
import CertiFFI.Card.Entry.CallSafety.PlatformStruct

noncomputable section
namespace CertiFFI.Card.Tests.Said
open CertiFFI.Card.Entry.CallSafety.Said CertiFFI.Card.Entry.CallSafety.Said.Listed
open CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.Region (Env)
open Claim (memory arg)
open Claim.Joint (Own Described Header History)
open IsaWitness.Std (State)
set_option autoImplicit false

def mp := mappingFor [] 32 [0]
local instance inp : SynCore.Input :=
  ⟨fun i => if i = 32 then 65 else 0, Vector.replicate 31 32, 128, false, 0⟩
def v := state mp 72
def env := multiOutputEnv inp.pageByte [] 72 [(32,2)]
theorem rwOK : mp.outputOK 32 2 = true := by decide +kernel
theorem rangeOK : mp.rangeOK 32 2 = true := by
  have h := rwOK
  simp only [Mapping.outputOK,Bool.and_eq_true] at h
  exact h.1.2

theorem rd : Access.ReadGrant v 32 2 := structRead mp 72 32 2 rfl rangeOK

theorem view : CertiFFI.Card.Walk.OpStep.ReadOK v (memory v) 32 2 65 := by
  apply readElement mp 72 32 2 65 rfl rangeOK
  intro j
  have e : j = 0 ∨ j = 1 := by omega
  rcases e with rfl | rfl <;> rfl

theorem wr : Access.WriteGrant env v 32 2 :=
  multiWriteGrant (a:=32) (x:=65) 72 (by simp) rwOK view (by decide) (by decide)

def b : Claim.Memory.Block := ⟨.reg 0,2,1,[⟨0,2,1,[]⟩],.update,false,false⟩
def a : Claim.Memory.ArrayArg := ⟨1,.reg 2,.fixed 2,.read⟩
def c : Claim.Joint.CodedArg := ⟨.reg 2,fun _ => some 2⟩
def d : Described where
  answer := .void
  blocks := [b]
  arrays := [a]
  coded := [c]
  allowed _ m := m.arrays.1 = textData [65] ∧ m.coded.1 = textData [65]
def m : Input d :=
  ⟨((#v[65],()),()),(textData [65],()),(),(),(textData [65],()),(),()⟩

def owner : Own := { Own.none with given := fun _ p n => p = 32 ∧ n = 2 }

theorem data (i : Nat) (hi : i < (textData [65]).length) :
    memory v (32 + BitVec.ofNat 64 i) = some (textData [65])[i] := by
  change i < 2 at hi
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl | rfl
  · exact view.bytes 0 (by decide)
  · exact view.bytes 1 (by decide)

theorem real : d.Finds 0 owner [] env v m := by
  refine ⟨⟨?_,trivial⟩,⟨?_,trivial⟩,⟨?_,trivial⟩,trivial,trivial,rfl,rfl⟩
  · change Claim.Memory.BlockGiven b env v (#v[65],())
    refine ⟨show (32#64) ≠ 0 by decide,rd.low,rfl,fun _ => ⟨rd,?_,?_⟩,fun _ => wr⟩
    · refine ⟨?_,trivial⟩
      intro i hi
      change i < 1 at hi
      have : i = 0 := by omega
      subst i
      exact view.bytes
    · exact ⟨fun _ _ => Or.inl rfl,trivial⟩
  · change Claim.Memory.ArrayGiven a env v (textData [65])
    refine ⟨rfl,rd.low,rfl,fun _ => ⟨rd,?_⟩,fun ne => False.elim (ne rfl)⟩
    intro i hi j hj
    change j < 1 at hj
    have : j = 0 := by omega
    subst j
    change memory v (32 + BitVec.ofNat 64 (1 * i) + BitVec.ofNat 64 0) =
      some (((textData [65])[i]?.getD 0).extractLsb' 0 8)
    change i < (textData [65]).length at hi
    simpa [List.getElem?_eq_getElem hi] using data i hi
  · exact ⟨show (32#64) ≠ 0 by decide,rfl,rd.low,rd,data⟩

theorem supp : Supported d := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.mp (show w ∈ [b] from hw)
    exact .reg (by decide)
  · intro w hw
    obtain rfl := List.mem_singleton.mp (show w ∈ [a] from hw)
    exact ⟨.reg (by decide),trivial⟩
  · intro w hw
    obtain rfl := List.mem_singleton.mp (show w ∈ [c] from hw)
    refine ⟨.reg (by decide),2,fun _ _ _ y _ e => (Option.some.inj e).symm⟩

def ds := emit 0 owner d
theorem translated : pieces 0 owner d = some ds := by
  unfold pieces
  rw [ite_eq_left supp]
  rfl

theorem ns : NoStored d := by
  intro w hw
  obtain rfl := List.mem_singleton.mp (show w ∈ [a] from hw)
  trivial

theorem present : NothingMissing d v := by
  intro w hw
  obtain rfl := List.mem_singleton.mp (show w ∈ [b] from hw)
  intro e
  contradiction

theorem txtA : TextFixed d [65] := by
  refine Or.inl ⟨rfl,.fixed 2,.read,Or.inl rfl,?_⟩
  intro s x h
  exact Or.inl (congrArg (fun y => Sigma.mk (β:=fun a : Claim.Memory.ArrayArg =>
    List (BitVec (a.size * 8))) a y) h.1.symm)

theorem txtC : TextFixed d [65] :=
  Or.inr ⟨c,rfl,fun _ _ h => Or.inl ⟨rfl,h.2.symm⟩⟩

def code : Claim.Code := ⟨0,⟨0,1,fun _ => 0xd503201f,fun _ => .nop,fun _ => .next 1⟩,fun _ => 4⟩
def head (d : Described) : Header where
  code _ := code
  kept := 19
  answer := .void
  assumed := [{entry := .at_ 4,room := 0,calls := [0],outside := .system (.told [.reg 0] 16),
               says := .dealing d [.reg 0]}]
  listed := [0]

def record (v : State) : Claim.Joint.Call := ⟨0,v,v,.none⟩
def index (d : Described) : Fin (head d).assumed.length := ⟨0,by exact Nat.zero_lt_succ _⟩
def words : (head d).assumed[index d].says.Words := ([],(),m)

theorem asked : (head d).Asked 0 owner env [] (record v) (index d) words :=
  ⟨rfl,rfl,rfl,m,real,⟨rfl,trivial⟩,⟨rfl,trivial⟩,rfl,rfl,rfl⟩
def empty (d : Described) : (head d).Held := ⟨(),(),(),(),(),(),()⟩
theorem follows : (head d).Follows 0 owner env (fun _ _ _ => True) v (empty d) [record v] :=
  ⟨trivial,fun _ => ⟨index d,words,trivial,asked⟩⟩
theorem cap : Captured (head d) 0 0 owner env [record v] d :=
  Listed.follows (j:=index d) (Or.inr ⟨[.reg 0],rfl⟩) follows
theorem allPresent : PresentAt (head d) 0 [record v] d := by
  intro _ _ h
  rw [Occurs] at h
  rcases h with ⟨rfl,_,_,_⟩ | no
  · exact present
  · exact False.elim no

def cs := calls (head d) 0 env owner [record v]
theorem right : cs (snap env owner [] v) ∧ S1 cs ds ∧ S2 cs ds ∧ S3 cs [65] ∧
    S1_as {guardFieldBase:=true} cs ds ∧ S2_as {guardFieldBase:=true} cs ds := by
  have R := (results cap).2 ds translated allPresent
  exact ⟨⟨[],record v,Or.inl ⟨rfl,rfl,rfl,by simp [head,record]⟩,rfl⟩,
    (R.2.2 ns).1,(R.2.2 ns).2,listedS3 cap txtA (by decide),R.1,R.2.1⟩

end CertiFFI.Card.Tests.Said
