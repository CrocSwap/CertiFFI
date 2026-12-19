/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionData.PairAccess

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- The `LDP` form's `SEE` index. -/
abbrev seeI : Int := IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex

/-- The pair's virtual address. -/
abbrev ldpVA (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (r : Regs) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn r +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x

/-- The EL0 GPR load descriptor for the drawn `D`. -/
abbrev ldpAcc (D : AccessDescriptor) (r : Regs) : AccessDescriptor :=
  IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D r

/-- The state with `s`'s post-prefix registers. -/
abbrev postSee (s : State) : State := { s with regs := Register.SEE.set seeI s.regs }

end CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk
