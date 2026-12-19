/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3Ret
set_option autoImplicit false
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK)
open ArmFull.Functions IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.Instruction.Translation IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.Export.LineCert (siteReg siteRet Ready)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std.Regime IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped

noncomputable def regsR : Regs := { regsK with _PC := 0x108#64 }

/-- `s` with its PC moved to `pc`. -/
def withPC (s : State) (pc : BitVec 64) : State := { s with regs := { s.regs with _PC := pc } }

noncomputable def stR : State := withPC (stK true) 0x108#64

/-- The code byte `i` of word 34 (VA `0x108`). -/
abbrev cr (i : Nat) : BitVec 8 := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.pageByte (0x108 + i)

/-- The one-word line `[RET]`: its words, site and register predicate. -/
abbrev wordsR : Nat → BitVec 32 := fun _ => retW

abbrev siteR : Nat → State → Prop := fun _ u => siteRet retW u

abbrev regsPR : Nat → Vector (BitVec 64) 31 → Prop := fun _ g => g = regsR.gpr

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3Ret
