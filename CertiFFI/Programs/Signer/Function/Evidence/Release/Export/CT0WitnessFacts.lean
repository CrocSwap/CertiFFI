module
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.CallNoSee
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.ModelCallsNoSee
public import CertiFFI.Card.Rules.Release.Export.CanonDraws
public import CertiFFI.Card.Bridge.Release.Export.DrawsPure
public import CertiFFI.Card.Rules.Release.Export.GicPendingMono
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Fetch
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Scope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0View

/-! # CT0 witness facts (D2122 X6)

The landed facts at the CT0 card witness state `stK` (with the canonical-draws, pure-descriptor
and GIC-pending facts the card cites), as ONE theorem: the conjunction of the landed theorems'
own types, proved by those theorems; and the three model facts the card's section premises take
(`s4_fetchInstr_stmt`, `CfgAtControlLocal`, `PrimNoSee`), closed here with their instances
resolved, so the card names no internal fact class. The card's single citation point for them
(boss Q1: one bundled export).
-/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- **X6**: the CT0 witness facts, bundled. -/
theorem ct0_witness_facts :
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.entryRun) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.userContentRegsEq_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.maintained) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfgScope) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.userP) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.emu) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfgAt_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.translate_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readByte_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.profInv) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.scope_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.limbPAs) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.normalLeaf_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readDescDisjoint_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.codeByte_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readsBacked_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfg0_stK) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.x0) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.quiet) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.chip) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.x1) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cfgAt_low) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.mem) ∧
    (type_of% @_root_.CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe) ∧
    (type_of% @_root_.CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean) ∧
    (type_of% @_root_.IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor) ∧
    (type_of% @_root_.CertiFFI.Card.Rules.Release.Export.GicPendingMono.instrCycle_gicPendingMono) ∧
    (type_of% @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.mem_stK_low) ∧
    IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧ IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧
    IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact
    ⟨@_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.entryRun,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.userContentRegsEq_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.maintained,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfgScope,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.userP,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.emu,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfgAt_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.translate_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readByte_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.profInv,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.scope_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.limbPAs,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.normalLeaf_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readDescDisjoint_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.codeByte_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readsBacked_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfg0_stK,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.x0,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.quiet,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.chip,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.x1,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cfgAt_low,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.mem,
     @_root_.CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_drawsSafe,
     @_root_.CertiFFI.Card.Rules.Release.Export.CanonDraws.canon_seeClean,
     @_root_.IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor,
     @_root_.CertiFFI.Card.Rules.Release.Export.GicPendingMono.instrCycle_gicPendingMono,
     @_root_.CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.mem_stK_low,
     IsaWitness.Export.S4.s4_fetchInstr, IsaWitness.Export.C2.cfgAtControlLocal,
     ⟨IsaWitness.Export.CallNoSee.primNoSee_call
       IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts
