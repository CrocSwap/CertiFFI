/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebRetStep
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.SetDataVALow
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-!
# `Release.Export.D2049.RetReadyVacuous`: `SvebRetStep.RetReady` is unsatisfiable

The D2157 basis for leaving `SvebM1b.ret_gpr` unexercised (reviewer-2 LOW, 13:28Z), and then
for deleting it (2026-12-17, D2189: no citer; it was in `SvebCardKit`). `RetReady r m`
asks every profiling operation to succeed from every state with registers `retRegs r` and memory
`m` while keeping the registers. But `SPESetDataVirtualAddress va` always writes the low 56 bits
of `va` into the data-virtual slot of `SPESampleAddress` (on both TBI branches). So `va = 0` and
`va = 1` cannot both keep the registers: `RetReady r m` is false for every `r` and `m`, and every
statement with `RetReady` among its hypotheses (the deleted `SvebM1b.ret_gpr`) was vacuous. Its
non-vacuous replacement is `SvebM1b.ret_gpr_K` (witnessed in `D2049.SvebKit12`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.RetReadyVacuous
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.ModelIface.Step.SetDataVALow (dvLow setDataVA_low)

/-- **D2049 witness of `SetDataVALow.setDataVA_low`**: `SPESetDataVirtualAddress 0` runs at the
CT0 witness state `stK true` (the closed `S3ProfileOff` facts: every profiling operation is quiet
from a debug-off user state). -/
theorem setDataVA_low_witness :
    ∃ (va : BitVec 64) (s t : State), SPESetDataVirtualAddress va s = .ok () t := by
  obtain ⟨t, h, -⟩ := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3ProfileOff.profileOff
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.stK true) (.speSetDataVA 0#64)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.off true)
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.user true)
  exact ⟨0#64, _, t, h⟩

/-- **`RetReady` is unsatisfiable.** For every `r` and `m`, the profiling operations
`speSetDataVA 0` and `speSetDataVA 1` cannot both succeed and keep the registers from a state with
registers `retRegs r` and memory `m`: the first leaves `0` in the low 56 bits of the data-virtual
slot of `SPESampleAddress`, and the second leaves `1` there. -/
theorem not_retReady (r : Regs) (m : Std.ExtHashMap Nat (BitVec 8)) :
    ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.RetReady r m := by
  rintro ⟨-, h⟩
  let st : State :=
    { (default : State) with regs := CertiFFI.Card.Rules.Release.Export.SvebM1b.retRegs r, mem := m }
  obtain ⟨t0, h0, e0, -⟩ := h st (.speSetDataVA 0#64) rfl rfl
  obtain ⟨t1, h1, e1, -⟩ := h st (.speSetDataVA 1#64) rfl rfl
  have l0 : dvLow t0.regs = (0#64).extractLsb' 0 56 := setDataVA_low 0#64 h0
  have l1 : dvLow t1.regs = (1#64).extractLsb' 0 56 := setDataVA_low 1#64 h1
  rw [e0] at l0
  rw [e1] at l1
  have := l0.symm.trans l1
  revert this
  decide

/-- So the deleted `SvebM1b.ret_gpr`'s `hreach` hypothesis (whose second conjunct is a `RetReady`)
never held at a reachable execute state: it was satisfiable only when no execute state is
reachable. -/
theorem not_retReady_reach (s0 : State) :
    ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.RetReady
      (Register.SEE.set IsaWitness.Forms.Impl.Forms.Branch.RET.form.seeIndex s0.regs) s0.mem :=
  not_retReady _ _

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.RetReadyVacuous
