module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts

/-! # CT0 witness facts, by name (D2122 I5)

Named projections of IsaWitness's one bundled export `ct0_witness_facts` (X6), so the card cites
only it. Each statement is the landed fact's own type. -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0WitnessFacts
set_option autoImplicit false

theorem entryRun : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.entryRun :=
  ct0_witness_facts.1
theorem seeReset_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.seeReset_stK :=
  ct0_witness_facts.2.1
theorem userContentRegsEq_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.userContentRegsEq_stK :=
  ct0_witness_facts.2.2.1
theorem maintained : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.maintained :=
  ct0_witness_facts.2.2.2.1
theorem cfgScope : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfgScope :=
  ct0_witness_facts.2.2.2.2.1
theorem userP : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.userP :=
  ct0_witness_facts.2.2.2.2.2.1
theorem emu : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.emu :=
  ct0_witness_facts.2.2.2.2.2.2.1
theorem cfgAt_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfgAt_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.1
theorem translate_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.translate_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.1
theorem readByte_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readByte_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.1
theorem profInv : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.profInv :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.1
theorem scope_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.scope_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.1
theorem limbPAs : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.limbPAs :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem normalLeaf_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.normalLeaf_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem readDescDisjoint_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readDescDisjoint_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem codeByte_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.codeByte_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem readsBacked_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.readsBacked_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cfg0_stK : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.cfg0_stK :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem x0 : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.x0 :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pc : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.pc :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem quiet : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.quiet :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem chip : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.chip :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem x1 : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.x1 :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cfgAt_low : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cfgAt_low :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ltbMem : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.mem :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem canon_drawsSafe : type_of% @IsaWitness.Release.Export.CanonDraws.canon_drawsSafe :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem canon_seeClean : type_of% @IsaWitness.Release.Export.CanonDraws.canon_seeClean :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem pure_AccessDescriptor : type_of% @DrawsPure.pure_AccessDescriptor :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem instrCycle_gicPendingMono : type_of% @IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem mem_stK_low : type_of% @CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.mem_stK_low :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem s4_fetchInstr : IsaWitness.Std.Cycle.s4_fetchInstr_stmt :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem cfgAtControlLocal : IsaWitness.Std.ArchFacts.CfgAtControlLocal :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem primNoSee : IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee :=
  ct0_witness_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WF
