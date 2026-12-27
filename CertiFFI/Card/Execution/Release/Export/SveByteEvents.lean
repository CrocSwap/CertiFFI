/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.EventsPrefix
import IsaWitness.ModelIface.Step.Export.S3Undef
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Log
public import CertiFFI.Card.Execution.Release.Export.SveByteFrame
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.S3TakeExcSveSme
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Step.Export.S3DataAbort

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier
set_option maxHeartbeats 500000
open IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr

theorem byteEventCases (k : Nat → Prog) (invalid bti : Bool) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    let result := (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s
    (EventPath s result ∧ ∃ e t, result = .error e t) ∨
      (invalid = false ∧ ∃ u, GateFrame s u ∧
        result = (k (lengthAt s.regs).toNat).run u) := by
  let v := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  let p := k (lengthAt s.regs).toNat
  have frame : GateFrame s v := GateFrame.bumps _ _
  have chip : MatchesChipFull gb10 v.regs := frame.1.symm ▸ matched
  have run : (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s =
      (gate bti (EodCases.eodW bti (if invalid then undefinedBody else checkSVE p))).run v := by
    cases hs : streaming s.regs <;>
      simp only [withVL, testRegs, IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_test,
        hs, Bool.false_eq_true, ite_false, ite_true,
        IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts.lengthSetup_run,
        IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1.run_peek,
        IsaWitness.Std.BtiStep.bumpsState_regs, v, p]
  dsimp only
  rw [run]
  rcases gateCases (checkSVE p) invalid bti v chip with ⟨ok, eq⟩ | undef | ⟨fault, bad⟩
  · rw [eq]
    cases framedAccessPath p v (gb10_noSME chip) with
    | normal t same step => exact .inr ⟨ok, t, frame.trans same, step⟩
    | undef t same step => exact .inl ⟨.undef t (frame.trans same) step, _, _, step⟩
    | vector t same el pos step =>
      obtain ⟨u, level, rec, _, _, _, _, entry⟩ := vectorEventEntry t el pos
      obtain ⟨e, z, err⟩ := (Facts.ae_take level rec u.regs._PC 0).err u
      exact .inl ⟨.vector t (frame.trans same) el pos step, e, z,
        step.trans (entry.trans err)⟩
    | fp t same el pos step =>
      refine .inl ⟨.fp t (frame.trans same) el pos step, ?_⟩
      have user := phase.1.user
      have hr := (frame.trans same).1
      obtain ⟨_, u, ⟨rec, level, _, _, rfl⟩, _, lead⟩ :=
        IsaWitness.ModelIface.Step.S3CallSub.fpTrap_handoff el t
          (hr ▸ user.noAArch32Above) (hr ▸ user.aa64el0) (hr ▸ user.aarch64)
      rw [fpEntry] at step
      rw [step, lead]
      exact (Facts.ae_take _ _ _ _).err _
  · exact .inl ⟨.undef v frame undef, _, _, undef⟩
  · obtain ⟨e, t, error⟩ := (Facts.ae_bte (pcBits v)).err v
    exact .inl ⟨.bti v frame bad, e, t, bad.trans error⟩

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof Leak IsaWitness.Std.Leak

theorem byteDecoderLog {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (fields : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b fields = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (finish : invalid = false → ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u →
      ExecInvW [] u u → ∀ e t, (k (lengthAt u.regs).toNat).run u = .error (.User e) t →
        e = .Error_ExceptionTaken ())
    (logged : invalid = false → ∀ u, DataMemoryBacked u → Mem.Store.MemPremises u →
      ExecInvW [] u u → MatchesChipFull gb10 u.regs →
      EventsPrefix u (resultState ((k (lengthAt u.regs).toNat).run u)))
    (post : RegisterExit ((__DecodeExecute (real := real) .__A64 (p.encode fields) :
      SailM Unit) x)) :
    EventsPrefix x (resultState ((__DecodeExecute (real := real) .__A64 (p.encode fields) :
      SailM Unit) x)) := by
  let s : State := {x with regs := Register.SEE.set key.desc.see x.regs}
  let b := featureAt x.regs .FEAT_BTI
  have seen : CycleExecReady s :=
    IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see inv.1.1.1
  have chip : MatchesChipFull gb10 s.regs := matched
  have eq := (byteGateDispatch (real := real) p step body casesEq fields x ready matched
    ram mem inv invalid k form finish).1
  rw [eq] at post ⊢
  rcases byteEventCases k invalid b s seen chip with ⟨path, e, t, err⟩ | ⟨ok, u, same, run⟩
  · have off := (chipLive s seen chip).2
    cases post with
    | normal _ good _ => rw [good] at err; cases err
    | undef _ bad _ | taken _ bad _ =>
      rw [bad] at path ⊢
      exact EventsPrefix.of_eq (errorLog seen off path).1
  · rw [run]
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      same.1 seen
    obtain ⟨backed, memory, state⟩ := sveWalkFrame (see := key.desc.see) ram mem inv
      same.1 same.2.1 live
    have pre : EventsPrefix x u := .of_eq same.2.2.2
    have log := logged ok u backed memory state (by rw [same.1]; exact chip)
    rw [same.1] at log
    exact pre.trans log

end CertiFFI.Card.Execution.Std.SveV1
