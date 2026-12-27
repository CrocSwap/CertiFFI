/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.ReadReadyView
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessSys
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessStart
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0FetchWord
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0LdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundlesDefs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrRetWitness

open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Rrv
set_option autoImplicit false
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.ReadReadyView
open CertiFFI.Card.Rules.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.ReadReadyView
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Std.UserView.Abi (View addr)
open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
open IsaWitness.Std.UserView.CycleExecuteFrames (pmu_ready_config cycleConfig_eq)

/-- `stS` after the cycle's fetch-address bookkeeping write (`userFetchAddr`: `ShouldAdvanceIT`,
`ShouldAdvanceSS`). -/
abbrev sB : State := { stS with regs := IsaWitness.ModelIface.Step.TwoRun.fetchAddrSet stS.regs }

/-- `s` one cycle count later: the same registers and memory (the hypotheses of the `*_congr`
claims), a different state. -/
def bumpC (s : State) : State := { s with cycleCount := s.cycleCount + 1 }

/-- The physical bytes `stK true`'s fetch and table walks read (its table pages and the code
word at `0x20080`): the `pubMem` of its `FetchReady` (not all memory). -/
abbrev fetchedPA (pa : Nat) : Prop := pa < 0x4000 ∨ (0x20080 ≤ pa ∧ pa < 0x20084)

/-- The EL0 GPR load descriptor at `stK true`. -/
abbrev accK : AccessDescriptor :=
  Mem.accGPR0 .MemOp_LOAD false false true default (stK true).regs

/-- The CT0 code word as an ELF image at load base 0: entry `0x80`, four bytes. -/
def imgK : Image :=
  ⟨0x80, 4, [LtbWitness.pageByte 0x80, LtbWitness.pageByte 0x81, LtbWitness.pageByte 0x82,
    LtbWitness.pageByte 0x83]⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Rrv
