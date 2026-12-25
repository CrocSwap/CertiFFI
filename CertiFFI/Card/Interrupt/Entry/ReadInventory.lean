/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ShortReads
public import CertiFFI.Card.Interrupt.Entry.DecodeLimits

/-! Reads of all exported decoder programs visited on the comparator path.
The TPIDR read has a separate proof and no FormData entry. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms
open CertiFFI.Card.Interrupt (shortReads mpamFields guestFields)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Reads that must agree. An access also reads the MPAM registers, but only for its
descriptor. The EL1 registers of `guestFields` play no part under a kernel at EL2. -/
def decoderReads : List Loc :=
  shortReads ++ [.pstate .BTYPE,.nzcv] ++
  [.HCRX_EL2,.GCSCRE0_EL1,.GCSPR_EL0,.TCR_EL2,.SPESampleEvents].map Loc.bBitVec_64

def readCheck (w : BitVec 32) : Bool :=
  match allForms.find? (matchesForm · w) with
  | none => false
  | some f =>
    match Export.data f with
    | none => decide (f = .mrs_aarch64_instrs_system_register_system)
    | some d => d.reads.all fun l => decide (l ∈ decoderReads ++ mpamFields ++ guestFields)

theorem readCheck_sound {w : BitVec 32} {f : Form} {d : FormData f}
    (check : readCheck w = true) (hit : allForms.find? (matchesForm · w) = some f)
    (data : Export.data f = some d) : d.reads ⊆ decoderReads ++ mpamFields ++ guestFields := by
  simp only [readCheck,hit,data,List.all_eq_true,decide_eq_true_eq] at check
  intro l hl
  exact check l hl

end CertiFFI.Card.Interrupt.Entry
end
