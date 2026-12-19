/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.C.Pattern.Transfer
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
public import CertiFFI.Card.Rules.Release.Export.SveV1.B.Dispatch
public import CertiFFI.Card.Execution.Release.Export.SveStoreDecode
public import CertiFFI.Card.Execution.Release.Export.SveLoadDecode
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.ArchFacts

import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFacts

public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.Pattern
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Execution.Std.SveV1.Pattern
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.SimdLength Exception IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Step.SveV1
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000


private theorem spMemory {s u z : State} (inv : ExecInvW [] s s)
    (same : u = {s with choiceOcc := u.choiceOcc})
    (bad : AArch64_SPAlignmentFault () u = .error (.User (.Error_ExceptionTaken ())) z) :
    z.mem = s.mem := by
  have hr : u.regs = s.regs := congrArg (·.regs) same
  have hm : u.mem = s.mem := congrArg (·.mem) same
  have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs hr inv.1.1.1
  have cfg : ExecFrame u.regs := by rw [hr]; exact inv.1.1.2.1
  obtain ⟨b, _, _, fr, ctx, quiet, take⟩ := spFaultRun phase cfg bad
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ :=
    ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed
      _ _ _ _ b ctx quiet).2 _ _ take).2
  exact mem.trans (fr.2.1.trans hm)

theorem dispatchChange {real : Type} [SailReal real] {key : DeltaKey}
    (p : Program key) (step : Step p) (body : Bool → p.Fields → Prog)
    (casesEq : p.cases = IsaWitness.Forms.Impl.EodCases.cases body key.desc.see [])
    (a : p.Fields) (x : State) (ready : Ready key x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ld imm invalid : Bool) (k : Nat → Prog)
    (form : ∀ b, body b a = withVL fun vl => gate b (EodCases.eodW b
      (if invalid then undefinedBody else checkSVE (k vl))))
    (program : k = if ld then loadFinish (p.encode a) imm else storeFinish (p.encode a) imm)
    (valid : invalid = false → imm = false → ((p.encode a).extractLsb' 16 5).toNat ≠ 31) :
    ∀ z, (__DecodeExecute (real := real) .__A64 (p.encode a) : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) z → z.mem ≠ x.mem →
      ∃ va acc, acc.acctype = .AccessType_SVE ∧
        SveAbortTrace va acc (Register.SEE.set key.desc.see x.regs) z := by
  intro z bad changed
  subst k
  have route := byteDispatchBy (real := real) p step body casesEq a x ready matched ram mem inv
    invalid _ form (by
      intro ok u ru mu iu e t err
      rcases CertiFFI.Card.Rules.Std.SveV1.Pattern.transferResult ld imm (p.encode a) (valid ok) ru mu iu with
        ⟨_, ran, _⟩ | ⟨_, ran, _⟩
      · cases err.symm.trans ran
      · cases err.symm.trans ran
        rfl) ByteStopL (byteGateL _ invalid)
  rcases route with h | ⟨ok, u, same, eq⟩
  · rcases h with ⟨t, _, eq⟩ | ⟨u, el, rec, frame, ctx, quiet, eq⟩
    · cases bad.symm.trans eq
    · obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ :=
        ((_root_.IsaWitness.Std.Exception.Iesb.takeException_observed
          el rec _ _ u ctx quiet).2 _ _ (eq.symm.trans bad)).2
      exact (changed (mem.trans frame.2.1)).elim
  have phase := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready key.desc.see inv.1.1.1
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs same.1 phase
  obtain ⟨ru, mu, iu⟩ := sveWalkFrame (see := key.desc.see) ram mem inv same.1 same.2.1 live
  rw [eq] at bad
  have ne : z.mem ≠ u.mem := fun e => changed (e.trans same.2.1)
  have hr : u.regs = Register.SEE.set key.desc.see x.regs := same.1
  rw [← hr]
  cases ld
  · rcases storeFinishControlKind (p.encode a) imm (valid ok) ru iu mu with
      ⟨t, ran, _⟩ | ⟨t, va, acc, ran, kind, trace, _⟩ | ⟨v, frame, sp⟩
    · cases bad.symm.trans ran
    · cases bad.symm.trans ran
      exact ⟨va, acc, kind, trace⟩
    · exact (ne (spMemory iu frame (sp.symm.trans bad))).elim
  · rcases loadFinishControl (p.encode a) imm ru iu mu with
      ⟨t, _, _, ran, _⟩ | ⟨t, va, acc, ran, kind, trace, _⟩ | ⟨v, frame, _, sp⟩
    · cases bad.symm.trans ran
    · cases bad.symm.trans ran
      exact ⟨va, acc, kind, trace⟩
    · exact (ne (spMemory iu frame (sp.symm.trans bad))).elim

end CertiFFI.Card.Execution.Std.SveV1.Pattern
