/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleJunction
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleSamples
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Witness
import CertiFFI.Card.Bridge.Sail.AbstractRealRat

open OSWitness.Deploy.MemLink (sealPos)
noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.JunctionTest
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
set_option autoImplicit false

open OSWitness.Deploy

/- One recorded step, with fixed launch, kernel, memory, post and output.
Only the cycle counter of the pre-state varies. No Sail success or
physical execution is claimed. -/
private def one (s : State) (d : Nat) : CycleObs :=
  ⟨{ SealPosWitness.emptyTrace with mem := s.mem },
    {s with cycleCount := s.cycleCount + d}, s⟩

private def proj (s : State) (d : Nat) : CycleProj where
  obs _ j := [one s d][j]?

private def raw (s : State) (d : Nat) : List RunStep :=
  [⟨0,false,.cycle,(one s d).start,s⟩]

private def sample (s : State) (out : List (BitVec 8) × List (BitVec 8)) : RealRun where
  init := s.mem
  start i := if i = 0 then some s else none
  states i := if i = 0 then [s] else []
  output := out

variable {O : OSContract} (D : DeploymentConstraints O)
  {s : State} {tidOf : Nat → O.Tid} {k : O.K}

private theorem sequence (el : s.regs.PSTATE.EL = 0#2) (d : Nat) :
    SeqRunKWith O Rat D tidOf (Recorded (proj s d) (sample s (O.Output k)))
      0 (sample s (O.Output k)) k (raw s d) [k,k] := by
  refine ⟨rfl,rfl,⟨?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i t ht
    cases i with
    | zero => cases ht; exact ⟨rfl,one s d,rfl,rfl,rfl⟩
    | succ => cases ht
  · intro t ht; cases ht; rfl
  · intro i a b _ hb; cases hb
  · intro i j a b _ hb lt
    cases j with
    | zero => omega
    | succ => cases hb
  · intro i t a ht ha _
    cases i with
    | zero => cases ht; cases ha; rfl
    | succ => cases ht
  · intro i t ht hn
    cases i with
    | zero => cases ht; cases hn
    | succ => cases ht
  · intro i t ht
    cases i with
    | zero => cases ht; rfl
    | succ => cases ht
  · intro i t _ _ _ _ ht h
    cases i with
    | zero => cases ht; cases h
    | succ => cases ht
  · intro i t b ht _ hb
    cases i with
    | zero => exact hb
    | succ => cases ht
  · intro i t ht _
    cases i with
    | zero => cases ht; exact ⟨el,el⟩
    | succ => cases ht

private theorem join (init : O.launch.init s k (tidOf 0)) (el : s.regs.PSTATE.EL = 0#2)
    (d : Nat) :
    let x := sample s (O.Output k)
    LaunchK O tidOf 0 x k ∧
    SeqRunKWith O Rat D tidOf (Recorded (proj s d) x) 0 x k (raw s d) [k,k] ∧
    (threadStates (raw s d) 0).map userSide = (x.states 0).map userSide ∧
    sealPos (proj s d) s.regs._PC x = some 0 ∧
    (endpoint x 0 (raw s d) 0 = some (one s d).start ↔ d = 0) := by
  have l : LaunchK O tidOf 0 (sample s (O.Output k)) k := ⟨s,rfl,init⟩
  have a := sequence (tidOf := tidOf) (k := k) D el d
  refine ⟨l,a,rfl,sealPos_eq_some_iff.mpr ⟨⟨one s d,rfl,rfl⟩,by intro i hi; omega⟩,?_,?_⟩
  · intro eq
    have h := congrArg (fun t : State => t.cycleCount) (Option.some.inj eq)
    change s.cycleCount = s.cycleCount + d at h
    omega
  · rintro rfl
    refine prefixEndDirect a l (j := 0) (u := ⟨0,false,.cycle,(one s 0).start,s⟩)
      rfl rfl (.inl rfl) ?_
    intro t ht
    cases ht
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitness (stS el)

/-- At the Linux launch witness both the intact step and the counter
mutation retain the same recorded-run and first-marker properties. -/
example {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    (dep : DeploymentConstraints (OSWitness.Linux.linuxOS vvar vdso fa)) (d : Nat) :
    let L := OSWitness.Linux.linuxOS vvar vdso fa
    let x := sample stS (L.Output (execW 0))
    LaunchK L id 0 x (execW 0) ∧
    SeqRunKWith L Rat dep id (Recorded (proj stS d) x) 0 x (execW 0) (raw stS d) [execW 0,execW 0] ∧
    (threadStates (raw stS d) 0).map userSide = (x.states 0).map userSide ∧
    sealPos (proj stS d) stS.regs._PC x = some 0 ∧
    (endpoint x 0 (raw stS d) 0 = some (one stS d).start ↔ d = 0) :=
  join (tidOf := id) dep (launch_stS vvar vdso fa 0) el d

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle.JunctionTest
end
