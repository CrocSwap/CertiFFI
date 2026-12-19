/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveByteNormal
public import CertiFFI.Card.Execution.Release.Export.SveByteExit
public import CertiFFI.Card.Execution.Release.Export.SveAbortExit
public import CertiFFI.Card.Execution.Release.Export.SveSp
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Decode
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.Cycle
open IsaWitness.Std.SimdLength IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 600000

theorem byteDecode {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (finish : invalid = false → ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u →
      ExecInvW [] u u →
      let result := (k (lengthAt u.regs).toNat).run u
      (∃ z, result = .ok () z ∧ CycleExecReady z ∧
        z.regs._PC = u.regs._PC ∧ z.regs.__BranchTaken = u.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = u.regs.__ThisInstrEnc) ∨
        (∃ z va acc, result = .error (.User (.Error_ExceptionTaken ())) z ∧
          acc.acctype = .AccessType_SVE ∧ SveAbortTrace va acc u.regs z) ∨
        ∃ v, v.regs = u.regs ∧ result = AArch64_SPAlignmentFault () v) :
    let decode : SailM Unit := __DecodeExecute (real := real) .__A64 (p.encode fields)
    RegisterRelease x key.desc.see decode ∧
      ∀ z, decode x = .ok () z →
        z.regs._PC = x.regs._PC ∧ z.regs.__BranchTaken = x.regs.__BranchTaken ∧
        z.regs.__ThisInstrEnc = x.regs.__ThisInstrEnc := by
  dsimp only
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
  have frame := inv.1.1.2.1
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see phase
  have post : RegisterExit ((body b fields).run s) ∧
      TerminalExit x key.desc.see ((body b fields).run s) := by
    rw [form]
    apply byteExit (s := s) (idx := key.desc.see) k invalid b phase frame rfl matched
    intro ok u same
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      same.1 seen
    obtain ⟨backed, memory, state⟩ := sveWalkFrame (see := key.desc.see) ram mem inv
      same.1 same.2.1 live
    have controls := state.1.1.2.1
    rw [← same.1]
    rcases finish ok u backed memory state with
      ⟨z, good, valid, _⟩ | ⟨z, va, acc, bad, kind, trace⟩ | ⟨v, regs, sp⟩
    · exact ⟨.normal z good valid, .normal z good (fun _ => valid.1.btt)⟩
    · obtain ⟨ep, hb, ne⟩ := abortExit live controls kind trace
      exact ⟨.taken z bad ep, .taken z bad (fun _ => hb) ne⟩
    · have vp := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs live
      obtain ⟨z, err, ep, hb, ne⟩ := spFaultExit vp (by rw [regs]; exact controls)
      exact ⟨.taken z (sp.trans err) ep, .taken z (sp.trans err) (fun _ => hb) ne⟩
  have actual : (__DecodeExecute (real := real) .__A64 (p.encode fields) : SailM Unit) x =
      (body b fields).run s := by
    rw [decodeNoRetry _ x phase, run]
    intro e u err
    rw [run] at err
    cases post.1 with
    | normal _ eq _ => rw [eq] at err; cases err
    | undef _ eq _ => rw [eq] at err; cases err; exact .inl rfl
    | taken _ eq _ => rw [eq] at err; cases err; exact .inr rfl
  have term := actual.symm ▸ post.2
  obtain ⟨⟨safe, retry⟩, kept⟩ := TerminalExit.release
    (m := __DecodeExecute (real := real) .__A64 (p.encode fields)) term
  refine ⟨⟨actual.symm ▸ post.1, term, safe, retry, kept⟩, ?_⟩
  intro z ok
  rw [actual, form] at ok
  obtain ⟨valid, u, same, ran⟩ := byteNormal k invalid b s matched ok
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1 seen
  obtain ⟨backed, memory, state⟩ := sveWalkFrame (see := key.desc.see) ram mem inv
    same.1 same.2.1 live
  rw [← same.1] at ran
  rcases finish valid u backed memory state with
    ⟨_, good, _, ctrl⟩ | ⟨_, _, _, bad, _⟩ | ⟨v, regs, sp⟩
  · rw [ran] at good
    cases good
    rw [same.1] at ctrl
    exact ctrl
  · rw [ran] at bad
    cases bad
  · have vp := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs live
    obtain ⟨_, err, _⟩ := spFaultExit vp (by rw [regs]; exact state.1.1.2.1)
    rw [sp, err] at ran
    cases ran

end CertiFFI.Card.Execution.Std.SveV1
