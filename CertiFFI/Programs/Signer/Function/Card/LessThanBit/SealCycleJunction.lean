/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleEndpoint
public import OSWitness.Standard.Statements

open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Card.OS.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
set_option autoImplicit false

open OSWitness.Deploy
variable {O : OSContract} {real : Type} [Sail.SailReal real] {D : DeploymentConstraints O}
  {tidOf : Nat → O.Tid} {main : Nat} {P : CycleProj} {x : RealRun}
  {seq : List RunStep} {ks : List O.K} {k0 : O.K}
  {j : Nat} {u : RunStep}


private theorem stateEq {s t : State} (reg : s.regs = t.regs) (mem : s.mem = t.mem)
    (oracle : s.choiceState = t.choiceState)
    (choices : s.choiceOcc = t.choiceOcc) (count : s.cycleCount = t.cycleCount)
    (output : s.sailOutput = t.sailOutput) (events : s.events = t.events) : s = t := by
  cases s
  cases t
  simp only at reg mem oracle choices count output events
  subst_vars
  rfl

private theorem regsEq {a b : ArmFull.Regs} (h : SamePend a b)
    (pend : ArmFull.Register.__GIC_Pending.get a = ArmFull.Register.__GIC_Pending.get b) : a = b := by
  obtain ⟨x, rfl⟩ := h
  have hx : x = ArmFull.Register.__GIC_Pending.get a := pend.symm
  subst hx
  have same : a.bank_Option_InterruptID.set .__GIC_Pending
      (a.bank_Option_InterruptID .__GIC_Pending) = a.bank_Option_InterruptID := by
    funext z; cases z <;> rfl
  simp [ArmFull.Register.__GIC_Pending, same]

/-- A sufficient raw-history check for the exact prefix junction. A
trailing environment write is allowed if the initial memory is restored, and
a trailing arrival if the same interrupt was pending before.
The choice source, choice occurrences, cycle counts, output and events matter. -/
theorem prefixEnd {c : CycleObs}
    (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
    (launch : LaunchK O tidOf main x k0) (hj : seq[j]? = some u) (pre : u.pre = c.start)
    (restored : ∀ (m : Nat) (v : RunStep), m < j → seq[m]? = some v →
      v.post.mem ≠ v.pre.mem →
      (∀ (i : Nat) (t : RunStep), m ≤ i → i < j → seq[i]? = some t → t.env = true) →
      ∀ s, endpoint x main seq j = some s → s.mem = c.trace.mem)
    (arrived : ∀ (m : Nat) (v : RunStep), m < j → seq[m]? = some v →
      v.post.regs ≠ v.pre.regs →
      (∀ (i : Nat) (t : RunStep), m ≤ i → i < j → seq[i]? = some t → t.env = true) →
      ∀ s, endpoint x main seq j = some s →
        ArmFull.Register.__GIC_Pending.get s.regs = ArmFull.Register.__GIC_Pending.get c.start.regs)
    (other : ∀ s, endpoint x main seq j = some s →
      s.choiceState = c.pre.choiceState ∧ s.choiceOcc = c.pre.choiceOcc ∧ s.cycleCount = c.pre.cycleCount ∧
      s.sailOutput = c.pre.sailOutput ∧ s.events = c.pre.events) :
    let ys := threadStates (seq.take j) main
    prevState x main ys ys.length = some c.start := by
  obtain ⟨s,hs,pend,changeRegs,change⟩ := endpointFacts run launch hj
  obtain ⟨oracle,choices,count,out,events⟩ := other s hs
  have mem : s.mem = u.pre.mem := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨m,v,lt,hv,changed,trail⟩ := change ne
    apply ne
    rw [pre]
    exact restored m v lt hv changed trail s hs
  have reg : s.regs = u.pre.regs := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨m,v,lt,hv,changed,trail⟩ := changeRegs ne
    apply ne
    refine regsEq pend ?_
    rw [pre]
    exact arrived m v lt hv changed trail s hs
  rw [pre] at mem reg
  exact hs.trans (congrArg some (stateEq reg mem oracle choices count out events))

/-- At launch or immediately after an own step no trailing writes can
intervene. The extra state fields must still agree with the recording. -/
theorem prefixEndDirect {c : CycleObs}
    (run : SeqRunKWith O real D tidOf (Recorded P x) main x k0 seq ks)
    (launch : LaunchK O tidOf main x k0) (hj : seq[j]? = some u) (pre : u.pre = c.start)
    (direct : j = 0 ∨ ∃ (i : Nat) (t : RunStep), j = i + 1 ∧ seq[i]? = some t ∧ t.env = false)
    (other : ∀ s, endpoint x main seq j = some s →
      s.choiceState = c.pre.choiceState ∧ s.choiceOcc = c.pre.choiceOcc ∧
      s.cycleCount = c.pre.cycleCount ∧ s.sailOutput = c.pre.sailOutput ∧
      s.events = c.pre.events) :
    let ys := threadStates (seq.take j) main
    prevState x main ys ys.length = some c.start := by
  have none : ∀ (m : Nat), m < j →
      (∀ (i : Nat) (t : RunStep), m ≤ i → i < j → seq[i]? = some t → t.env = true) → False := by
    intro m lt trail
    rcases direct with rfl | ⟨i,t,rfl,hi,he⟩
    · omega
    · exact absurd ((trail i t (by omega) (Nat.lt_succ_self _) hi).symm.trans he) (by decide)
  exact prefixEnd run launch hj pre (fun m _ lt _ _ trail => (none m lt trail).elim)
    (fun m _ lt _ _ trail => (none m lt trail).elim) other

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
end
