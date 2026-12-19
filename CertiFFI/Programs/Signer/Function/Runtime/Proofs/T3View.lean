/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Setup
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Never

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

theorem view_three (a : Setup) (k₀ k₁ k₂ k₃ kf : LinuxK)
    (s u v t p : State) (out : List (BitVec 8) × List (BitVec 8))
    (start : LaunchK a.r.os a.r.tidOf a.r.main (runN a.r.main s [u,v,t] out) k₀)
    (steps :
      let x := runN a.r.main s [u,v,t] out
      let D := a.deploy (· = x)
      let tid := a.r.tidOf a.r.main
      OwnStep a.r.os Rat D tid k₀ s k₁ u ∧
      OwnStep a.r.os Rat D tid k₁ u k₂ v ∧
      OwnStep a.r.os Rat D tid k₂ v k₃ t ∧
      EnvChain a.r.os D tid k₃ t kf p)
    (output : a.r.os.Output kf = out) :
    let x := runN a.r.main s [u,v,t] out
    CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data a.r.os Rat (a.deploy (· = x))
      a.r.tidOf a.r.main x k₀ [u,v,t] [k₀,k₁,k₂,k₃] := by
  obtain ⟨h0,h1,h2,env⟩ := steps
  refine ⟨start,by simp [runN],rfl,rfl,?_,k₃,t,kf,p,rfl,rfl,env,output⟩
  intro i b c k l hb hc hk hl
  cases i with
  | zero =>
    rw [runN_initial] at hb
    cases hb
    cases hc
    cases hk
    cases hl
    exact h0
  | succ i =>
    cases i with
    | zero =>
      cases hb
      cases hc
      cases hk
      cases hl
      exact h1
    | succ i =>
      cases i with
      | zero =>
        cases hb
        cases hc
        cases hk
        cases hl
        exact h2
      | succ i => simp at hc

end CertiFFI.Programs.Signer.Runtime.T3
