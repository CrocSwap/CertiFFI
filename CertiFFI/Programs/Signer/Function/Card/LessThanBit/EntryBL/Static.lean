/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Proofs.A64Refs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Census

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Abi.A64Refs CertiFFI.Programs.Signer.Runtime
open SignerFacts
open MimallocP2 (segWord)
set_option autoImplicit false

def calls := candidateRows.filter call
def pages := candidateRows.filter pageAdd

def inText (pc : Nat) : Prop :=
  Facts.load1Vaddr ≤ pc ∧ pc + 4 ≤ Facts.load1Vaddr + Facts.load1Filesz ∧
    (pc - Facts.load1Vaddr) % 4 = 0

instance (pc : Nat) : Decidable (inText pc) := by unfold inText; infer_instance

/-- Check all four generated PT_LOAD flags and the bound used for the scans. -/
theorem layout :
    Facts.load0Flags % 2 = 0 ∧ Facts.load1Flags % 2 = 1 ∧
    Facts.load2Flags % 2 = 0 ∧ Facts.load3Flags % 2 = 0 ∧
    Facts.load1Filesz = Facts.load1Memsz ∧ Facts.load1Filesz ≤ 4096 * 32 * 32 ∧
    Facts.load1Vaddr % 4 = 0 ∧ Facts.load1Filesz % 4 = 0 := by decide +kernel

private def rowOk (r : Row) : Bool :=
  decide (inText r.1) && segWord r.1 == r.2 && relevant Facts.lessThanBitOff r.1 r.2 &&
  ok r && (direct Facts.lessThanBitOff r.1 r.2 == call r) &&
  (pageRef Facts.lessThanBitOff r.1 r.2 == pageAdd r) &&
  (!pageAdd r || decide (inText (r.1+4)))

set_option maxRecDepth 4096 in
private theorem rows_ok : candidateRows.all rowOk = true := by decide +kernel

/-- Counts are over distinct instruction addresses. -/
theorem counts : calls.length = 11 ∧ pages.length = 13 ∧
    (candidateRows.map Prod.fst).Nodup := by decide +kernel

theorem prior_ret : inText (Facts.lessThanBitOff - 4) ∧
    segWord (Facts.lessThanBitOff - 4) = 0xd65f03c0 := by decide +kernel

theorem row_ok {pc w : Nat} (h : (pc, w) ∈ candidateRows) :
    inText pc ∧ segWord pc = w ∧ relevant Facts.lessThanBitOff pc w = true ∧
    (call (pc,w) = true ∨ pageAdd (pc,w) = true) ∧
    direct Facts.lessThanBitOff pc w = call (pc,w) ∧
    pageRef Facts.lessThanBitOff pc w = pageAdd (pc,w) ∧
    (pageAdd (pc,w) = true → inText (pc+4)) := by
  have t := List.all_eq_true.mp rows_ok _ h
  simp only [rowOk, ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at t
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := t
  exact ⟨a,b,c,d,e,f,fun hp => g.resolve_left (by simp [hp])⟩

/-- Reduce membership to the one band containing the source PC. -/
theorem scanned {pc : Nat} (src : inText pc)
    (h : relevant Facts.lessThanBitOff pc (segWord pc) = true) :
    ∃ i < 32, (pc, segWord pc) ∈ band i := by
  obtain ⟨ha, hb, hc⟩ := src
  have hl := layout.2.2.2.2.2.1
  let d := pc - Facts.load1Vaddr
  let i := d / (4096 * 32)
  have chunk : 32*i + d/4096 % 32 = d/4096 := by unfold i; omega
  refine ⟨i, by unfold i d; omega, ?_⟩
  unfold band
  apply scan_mem (c := d/4096 % 32) (p := d%4096/32) (i := d%32/4) (by omega) _ _ h
  · unfold d at *
    omega
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.mod_lt (d/4096)
      (by decide : 0 < 32)), List.getElem?_drop, chunk, segWord, d]
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
