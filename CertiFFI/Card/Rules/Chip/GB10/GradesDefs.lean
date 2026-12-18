/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.ClaimCard
public import CertiFFI.Grades.Interface.Config
public import IsaWitness.Chip.Export.InstructionData.GB10.MemModel
public import IsaWitness.ModelIface.Core.Interface.Vocab

namespace CertiFFI.Card.Rules.Chip.GB10.Grades
set_option autoImplicit false
@[expose] public section
open CertiFFI.Grades
open IsaWitness.Chip.GB10.MemModel

/-- NVIDIA GB10 L2 security-grade configuration (standard EL0 memory model). -/
def gb10GradeConfig : GradeConfig :=
  { dit := true
  , sb := true
  , ssbs := true
  , csv2 := true
  , csv3 := true
  , bti := true
  , pac := true
  , memConfig := gb10MemConfig
  }

/-- NVIDIA GB10 L2 security-grade configuration (mixed-size EL0 memory model). -/
def gb10MixedGradeConfig : GradeConfig :=
  { gb10GradeConfig with memConfig := gb10MixedMemConfig }

/-- **MED-V2**: L2 GB10-bound release claim card pinning `chipCfg := gb10GradeConfig`
    inside Lean's type system (no hand-built `cfg` possible). -/
abbrev GB10ClaimCard (specRel : (IsaWitness.Std.State → IsaWitness.Std.State) → Prop)
    (sig : AbiSignature) :=
  TypedClaimCard gb10GradeConfig specRel sig

/-- **MED-U' + MED-V2**: L2 GB10 prototype-bound release claim card pinning
    both `chipCfg := gb10GradeConfig` and `AbiSignature.ofProto proto`. -/
abbrev GB10ProtoClaimCard
    (specRel : (IsaWitness.Std.State → IsaWitness.Std.State) → Prop)
    (proto : AbiProto) :=
  ProtoClaimCard gb10GradeConfig specRel proto

/-- **MED-U'' + MED-V2**: L2 GB10 prototype-bound release claim card V2 pinning
    `chipCfg := gb10GradeConfig`, `AbiSignature.ofProtoV2 proto`, and entry
    pointer register bindings. -/
abbrev GB10ProtoClaimCardV2
    (specRel : (IsaWitness.Std.State → IsaWitness.Std.State) → Prop)
    (proto : AbiProtoV2) :=
  ProtoClaimCardV2 gb10GradeConfig specRel proto

end
end CertiFFI.Card.Rules.Chip.GB10.Grades
