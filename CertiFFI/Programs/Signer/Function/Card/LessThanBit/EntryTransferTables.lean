/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferWalk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferLayout
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
public import CertiFFI.Card.Rules.Release.Export.OsMaintainedSeeReset

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- With the exact two-operand label the card's read/descriptor separation
also covers every table byte at fetch. The walk may fail after reading it.
A TBID fetch can check more upper bits than a data read, never fewer. -/
theorem operand_tables {s : State} {base pa pb : BitVec 64}
    (entry : CardEntryS base pa pb s) :
    TablesPublic (fun p => ¬ operandPAs s pa pb p)
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } := by
  rintro va c acc cfg a rd i hi ⟨o, _, n, _, read⟩
  rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at cfg
  have mem : memOf (seeReset s) = memOf s := rfl
  have hpa : el0ReadPA? (seeReset s) (o + 8#64 + BitVec.ofNat 64 n) = some (a + i) := by
    simpa only [el0ReadPA?, cfgAt_seeReset, mem] using read
  refine entry.rdd _ va c (a + i) (by rwa [cfgAt_seeReset]) hpa a ?_ i hi rfl
  change a ∈ (translate c (memOf s) acc va).reads at rd
  rw [mem]
  exact data_reads rd

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
