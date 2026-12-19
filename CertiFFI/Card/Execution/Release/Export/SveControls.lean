/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveControlsDefs
public import CertiFFI.Card.Execution.Release.Export.SveRegister
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Step.Export.S3Undef

public section
open IsaWitness
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.ModelFacts.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

variable {s z : State} {w : BitVec 32} {real : Type} [SailReal real]

private theorem gateNormal (b : Bool) (p : Prog) (matched : MatchesChipFull gb10 s.regs)
    (normal : ∀ u : State, p.run u = .ok () z → RegisterControls u.regs z.regs)
    (ran : (IsaWitness.Std.SveV1.gate b (EodCases.eodW b (checkSVE p))).run s = .ok () z) :
    RegisterControls s.regs z.regs := by
  have on : enabled s.regs = true := by simp [enabled, gb10_sve matched]
  have check (ok : (checkSVE p).run s = .ok () z) : RegisterControls s.regs z.regs := by
    cases framedAccessPath p s (gb10_noSME matched) with
    | normal t same eq =>
      rw [← same.1]
      exact normal t (eq.symm.trans ok)
    | undef t same eq => rw [eq] at ok; cases ok
    | vector t same el supported eq =>
      obtain ⟨_, _, err⟩ := ae_sveTrap_u el t
      rw [eq, err] at ok
      cases ok
    | fp t same el supported eq =>
      obtain ⟨_, _, err⟩ := ae_fpTrap_u el t
      rw [eq, SimdAccess.Facts.fpTrap_result, err] at ok
      cases ok
  simp only [IsaWitness.Std.SveV1.gate, testRegs, Run.Facts.Part1.run_test, on, ite_true, EodCases.eodW] at ran
  split at ran
  · rw [Run.Facts.Part1.run_test] at ran
    split at ran
    · obtain ⟨e, u, eq⟩ := (AlwaysErr.Facts.ae_bte (pcBits s)).err s
      unfold EodCases.bteCall at ran
      rw [Run.Facts.Part1.run_call] at ran
      have err : (Call.exc (.branchTargetException (pcBits s))).run s = .error e u := eq
      rw [err] at ran
      cases ran
    · exact check ran
  · exact check ran

private theorem lengthNormal (b : Bool) (k : Nat → Prog) (matched : MatchesChipFull gb10 s.regs)
    (normal : ∀ vl (u : State), (k vl).run u = .ok () z → RegisterControls u.regs z.regs)
    (ran : (IsaWitness.Std.SveV1.withVL fun vl => IsaWitness.Std.SveV1.gate b (EodCases.eodW b (checkSVE (k vl)))).run s = .ok () z) :
    RegisterControls s.regs z.regs := by
  have frame := GateFrame.bumps (lengthSites (streaming s.regs) s.regs) s
  rw [← frame.1]
  refine gateNormal b (k (lengthAt s.regs).toNat) (by rw [frame.1]; exact matched) (normal _) ?_
  cases hs : streaming s.regs <;>
    simpa only [IsaWitness.Std.SveV1.withVL, testRegs, Run.Facts.Part1.run_test, hs, Bool.false_eq_true, ite_false,
      ite_true, IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.lengthSetup_run,
      Run.Facts.Part1.run_peek, IsaWitness.Std.BtiStep.bumpsState_regs] using ran

private theorem cntbNormal (x : Cntb.Fields) (b : Bool) (matched : MatchesChipFull gb10 s.regs)
    (ran : (Cntb.body b x).run s = .ok () z) : RegisterControls s.regs z.regs := by
  refine gateNormal b (Cntb.finish x.imm4 x.pattern x.rd) matched ?_ ran
  intro u ok
  obtain ⟨t, run, regs⟩ := Finish.cntb_finish_returns x.imm4 x.pattern x.rd u
  rw [show z = t from (EStateM.Result.ok.inj (ok.symm.trans run)).2, regs]
  unfold Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem dupNormal (x : Dup.Fields) (b : Bool) (matched : MatchesChipFull gb10 s.regs)
    (ran : (IsaWitness.Forms.Impl.Forms.Sve.Dup.body b x).run s = .ok () z) :
    RegisterControls s.regs z.regs := by
  refine lengthNormal b (fun vl => IsaWitness.Std.SveV1.Dup.finish (Dup.destination x) vl (Dup.width x) x.rn)
    matched ?_ ran
  intro vl u ok
  obtain ⟨v, _, run, regs⟩ :=
    Finish.dup_finish_returns (Dup.destination x) vl (Dup.width x) x.rn u
  rw [show z = v from (EStateM.Result.ok.inj (ok.symm.trans run)).2, regs]
  exact ⟨rfl, rfl, rfl⟩

private theorem ptrueNormal (x : Ptrue.Fields) (b : Bool) (matched : MatchesChipFull gb10 s.regs)
    (ran : (IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body b x).run s = .ok () z) :
    RegisterControls s.regs z.regs := by
  refine lengthNormal b (fun vl => IsaWitness.Std.SveV1.Ptrue.finish (Ptrue.destination x) vl (Ptrue.width x) x.pattern)
    matched ?_ ran
  intro vl u ok
  obtain ⟨v, _, run, regs, _⟩ :=
    Finish.ptrue_finish_returns (Ptrue.destination x) vl (Ptrue.width x) x.pattern u
  rw [show z = v from (EStateM.Result.ok.inj (ok.symm.trans run)).2, regs]
  exact ⟨rfl, rfl, rfl⟩

private theorem whileloNormal (x : Whilelo.Fields) (b : Bool)
    (matched : MatchesChipFull gb10 s.regs)
    (ran : (IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body b x).run s = .ok () z) :
    RegisterControls s.regs z.regs := by
  refine lengthNormal b (fun vl => IsaWitness.Std.SveV1.Whilelo.finish (Whilelo.destination x) vl
      (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm)
    matched ?_ ran
  intro vl u ok
  obtain ⟨v, _, _, run, regs, _⟩ :=
    Finish.whilelo_finish_returns (Whilelo.destination x) vl
      (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm u
  rw [show z = v from (EStateM.Result.ok.inj (ok.symm.trans run)).2, regs]
  exact ⟨rfl, rfl, rfl⟩


private theorem registerNormal {k : DeltaKey}
    (p : Program k) (facts : ProgramFacts p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body k.desc.see [])
    (exit : ∀ x b t, ReadyBtiStep.ExecutionConfig t.regs → CycleExecReady t →
      ThisInstrA64 t.regs → MatchesChipFull gb10 t.regs → RegisterExit ((body b x).run t))
    (normal : ∀ {u : State} x b, MatchesChipFull gb10 u.regs → (body b x).run u = .ok () z →
      RegisterControls u.regs z.regs)
    (hit : w &&& k.desc.mask = k.desc.value) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    RegisterControls s.regs z.regs := by
  obtain ⟨x, rfl⟩ := facts.onto w hit
  have eq := registerDispatch (real := real) p facts.step body casesEq x s ready phase enc
    matched (exit x)
  let b := featureAt s.regs .FEAT_BTI
  let c := IsaWitness.Forms.Impl.EodCases.caseB body k.desc.see [] b
  have mem : c ∈ p.cases := by
    rw [casesEq]
    unfold c IsaWitness.Forms.Impl.EodCases.cases
    cases b <;> simp
  have ctx : c.ctx.Holds s.regs := by
    intro a ha
    change a ∈ [Atom.feature .FEAT_BTI b] at ha
    rw [List.mem_singleton.mp ha]
    simp [Atom.holds, b]
  rw [eq.1, facts.step c mem real x _ s ready ctx] at ran
  have h := normal (u := {s with regs := Register.SEE.set k.desc.see s.regs}) x b matched ran
  exact h

theorem registerControls {k : DeltaKey} (reg : RegisterKey k)
    (hit : w &&& k.desc.mask = k.desc.value) (ready : Ready k s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.regs._PC = s.regs._PC ∧ z.regs.__BranchTaken = s.regs.__BranchTaken ∧
      z.regs.__ThisInstrEnc = s.regs.__ThisInstrEnc := by
  cases k <;> try contradiction
  case cntb =>
    exact registerNormal Cntb.program cntbFacts IsaWitness.Forms.Impl.Forms.Sve.Cntb.body
      rfl cntbExit cntbNormal hit ready phase enc matched ran
  case dup =>
    exact registerNormal Dup.program dupFacts IsaWitness.Forms.Impl.Forms.Sve.Dup.body
      rfl dupExit dupNormal hit ready phase enc matched ran
  case ptrue =>
    exact registerNormal Ptrue.program ptrueFacts IsaWitness.Forms.Impl.Forms.Sve.Ptrue.body
      rfl ptrueExit ptrueNormal hit ready phase enc matched ran
  case whilelo =>
    exact registerNormal Whilelo.program whileloFacts IsaWitness.Forms.Impl.Forms.Sve.Whilelo.body
      rfl whileloExit whileloNormal hit ready phase enc matched ran

end CertiFFI.Card.Execution.Std.SveV1
