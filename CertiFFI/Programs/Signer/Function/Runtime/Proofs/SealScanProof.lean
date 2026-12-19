/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealScan
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealLayout

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3.Scan
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std.UserView.Abi
open OSWitness.Contract (UserSide userSide)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std (State)

theorem table_iff {v : View} {p : VA} {len : Nat} {next : VA → Bool} :
    table v p len next = true ↔ ∀ i, i < len →
      ∃ w, read64 v (addr p (8 * i)) = some w ∧ (w ≠ 0 → next w = true) := by
  simp only [table, List.all_eq_true, List.mem_range]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  cases read64 v (addr p (8 * i)) with
  | none => simp
  | some w =>
    by_cases h : w = 0#64 <;> simp [h]

/-- A single view supplies the root, every table word and the counters.
The equivalence does not supply a scan result for any actual execution. -/
theorem check_iff {L : AllocLayout} {u : UserSide} (wf : L.WF) :
    check L (abiView u) u.regs.tlsRW = true ↔ SealAlloc L u := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, SealAlloc,
    wf, true_and, tables]
  cases read64 (abiView u) L.pageMap with
  | none => simp
  | some p =>
    simp only [Option.any_some, Bool.and_eq_true, bne_iff_ne, table_iff, owners,
      beq_iff_eq, Option.some.injEq, exists_eq_left']

theorem allocation {r : LaunchRecord} {bits : Nat} {s : State}
    (h : check (layout r bits) (abiView (userSide s)) (userSide s).regs.tlsRW = true) :
    SealAlloc (layout r bits) (userSide s) :=
  (check_iff (layout_fields r bits).2.2.2.2).mp h

end CertiFFI.Programs.Signer.Runtime.T3.Scan
