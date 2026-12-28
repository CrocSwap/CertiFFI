/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.TwoRunTable
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Frame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard

/-! D2507. DIT and NZCV in the EL0 envelope. The execution interval in `step`
begins after fetch and userMid and includes SyncEnd. The write sets concern
the explicit form writes. The invariant rules also cover CT0's auxiliary steps. -/
open IsaWitness.Release.TwoRun.Dit (Effect EndReady Op Ready Retired Runs alu_inv clear ct0_writes restore16 ret_inv save16 step wrapper_writes write_keeps xFp_safe)
public section
open Sail ArmFull IsaWitness.ModelIface.Model IsaWitness.Std
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CTDit
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

export CertiFFI.Card.Rules.Release.TwoRun.Dit (see_keeps)
export IsaWitness.Release.TwoRun.Dit (Op Ready EndReady Retired Effect Runs step clear save16 restore16 ct0_writes wrapper_writes xFp_safe write_keeps alu_inv ret_inv)

/-- Lift the LDP card invariant across walks, memory-view changes and SEE.
Use `write_keeps` separately at each of the two destination writes. -/
theorem ldp_inv (b : BitVec 1) {r : Regs} {I : State → Prop}
    (h : CT0LdpCard.LdpCoreInv r I) :
    CT0LdpCard.LdpCoreInv r (fun s => I s ∧ s.regs.PSTATE.DIT = b) := by
  obtain ⟨o, u, w, v, a⟩ := h
  exact ⟨fun s h => o s h.1, fun s h => u s h.1, fun s h => w s h.1,
    fun s t hr hv h => ⟨v s t hr hv h.1, by rw [hr]; exact h.2⟩,
    fun n s h => ⟨a n s h.1, h.2⟩⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CTDit
