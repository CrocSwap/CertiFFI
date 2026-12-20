/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.OriginInput
public import CertiFFI.Card.Interrupt.FetchOffGICDefs
public import IsaWitness.Release.Export.OriginsTop
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-! D2842 (H1). The event origins of the top-level instruction from EL0, with no
`Orig` premise: IsaWitness `OriginsTop.machineTop_hwISA_origins` with its three
model instances closed, and its `NoGICFetch` at the reset PC supplied by the
per-step fetch-off-GIC fact (D2785/D2787). -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
set_option autoImplicit false

attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance high]
  CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

/-- Every event of one top-level cycle from the reset view of `pre`, on the observed
memory, has an EL0 origin, and its table-walk writes stay in the walk. -/
theorem machineTopOrigins {x : HwTrace} {pre : State} {m' : Mem}
    (h : HwISA (IsaWitness.Std.Cycle.machineTop Rat) x (resetSeeV42 pre) m')
    (hctrl : OriginControls { pre with mem := x.mem })
    (hdis : ReadDescDisj { pre with mem := x.mem })
    (fetch : FetchNoGIC.FetchOffGIC { pre with mem := x.mem }) :
    ClsTouchesEl0 { pre with mem := x.mem } x.log ∧
      TTWWritesInWalk { pre with mem := x.mem } x.log :=
  IsaWitness.Release.Export.OriginsTop.machineTop_hwISA_origins Rat h (resetOriginRegs pre)
    hctrl hdis fetch

end CertiFFI.Card.Interrupt
end
