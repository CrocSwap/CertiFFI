/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveByteNormal
public import IsaWitness.Release.Export.SveAccess
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.Release.Export.SveGateFrame
public import IsaWitness.Release.Export.SveBaseLog
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.P.Decode
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Std.SveV1 (beforeTerminal byteNormal bytePath gateBodyBranch gateBodyReceipt)
open IsaWitness.Std.SveV1.TerminalExit (normal taken undef)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.SimdLength IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
theorem byteSitePath {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (inv : ExecInvW [] x x) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b (checkSVE (k vl))))
    (good : State → Prop) (fault : State → State → Prop)
    (finish : ∀ u, u.regs = Register.SEE.set key.desc.see x.regs → u.mem = x.mem →
      let res := (k (lengthAt x.regs).toNat).run u
      (∃ t, res = .ok () t ∧ good t) ∨
      ∃ t, res = .error (.User (.Error_ExceptionTaken ())) t ∧ fault u t) :
    let res := (__DecodeExecute (real := real) .__A64 (p.encode fields) : SailM Unit) x
    let entry := Register.SEE.set key.desc.see x.regs
    (∀ t, res = .ok () t → good t) ∧
    ∀ t, res = .error (.User (.Error_ExceptionTaken ())) t →
      (SveGateReceipt entry t ∧ t.regs.__BranchTaken = true ∧ t.regs.PSTATE.EL ≠ EL0) ∨
      ∃ u, u.regs = entry ∧ u.mem = x.mem ∧ CycleExecReady u ∧
        (k (lengthAt x.regs).toNat).run u = .error (.User (.Error_ExceptionTaken ())) t ∧
        fault u t := by
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  let b := featureAt x.regs .FEAT_BTI
  let c := IsaWitness.Forms.Impl.EodCases.caseB body key.desc.see [] b
  have hc : c ∈ p.cases := by
    rw [casesEq]
    unfold c IsaWitness.Forms.Impl.EodCases.cases
    cases b <;> simp
  have ctx : c.ctx.Holds x.regs := by
    intro a ha
    change a ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, b]
  have run : (__DecodeA64 (real := real) x.regs._PC.toNat (p.encode fields) : SailM Unit) x =
      (body b fields).run s := step c hc real fields _ x ready ctx
  have phase := inv.1.1.1
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see phase
  have chip : MatchesChipFull gb10 s.regs := matched
  have route : body b fields = withVL fun vl => gate b (EodCases.eodW b
      (if false then undefinedBody else checkSVE (k vl))) := form b
  rw [route] at run
  have paths := bytePath k false b s chip
  dsimp only
  rw [decodeNoRetry _ x phase, run]
  · constructor
    · intro t ok
      obtain ⟨_, u, same, eq⟩ := byteNormal k false b s chip ok
      rcases finish u same.1 same.2.1 with ⟨_, ran, g⟩ | ⟨_, bad, _⟩
      · cases eq.symm.trans ran
        exact g
      · cases eq.symm.trans bad
    · intro t err
      rcases paths with ⟨v, same, path, pre⟩ | ⟨_, u, same, eq⟩
      · rw [err] at path
        have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
          same.1 seen
        have mt : MatchesChipFull gb10 v.regs := same.1.symm ▸ chip
        have h := gateBodyReceipt live mt path
        rw [same.1] at h
        refine .inl ⟨h, gateBodyBranch live mt path, ?_⟩
        rw [err] at pre
        cases beforeTerminal (idx := key.desc.see) ⟨phase.1.off, phase.1.user⟩
            inv.1.1.2.1 phase.2.2.1 same.1 pre with
        | normal _ eq _ => cases eq
        | undef _ eq _ => cases eq
        | taken _ eq _ upper => cases eq; exact upper
      · have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
          same.1 seen
        have bad := eq.symm.trans err
        rcases finish u same.1 same.2.1 with ⟨_, ran, _⟩ | ⟨_, ran, failure⟩
        · cases bad.symm.trans ran
        · cases bad.symm.trans ran
          exact .inr ⟨u, same.1, same.2.1, live, bad, failure⟩
  · intro e t err
    rw [run] at err
    rcases paths with ⟨v, same, _, pre⟩ | ⟨_, u, same, eq⟩
    · rw [err] at pre
      cases beforeTerminal (idx := key.desc.see) ⟨phase.1.off, phase.1.user⟩
          inv.1.1.2.1 phase.2.2.1 same.1 pre with
      | normal _ eq _ => cases eq
      | undef _ eq _ => cases eq; exact .inl rfl
      | taken _ eq _ _ => cases eq; exact .inr rfl
    · have bad := eq.symm.trans err
      rcases finish u same.1 same.2.1 with ⟨_, ran, _⟩ | ⟨_, ran, _⟩
      · cases bad.symm.trans ran
      · cases bad.symm.trans ran
        exact .inr rfl

end CertiFFI.Card.Rules.Std.SveV1
