/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Static
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan00
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan01
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan02
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan03
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan04
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan05
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan06
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan07
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan08
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan09
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan10
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan11
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan12
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan13
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan14
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Scan15

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Abi.A64Refs CertiFFI.Programs.Signer.Runtime
open MimallocP2 (segWord)
set_option autoImplicit false

private theorem band_eq (i : Nat) (h : i < 32) : band i = proposed i := by
  match i with
  | 0 => exact scan0
  | 1 => exact scan1
  | 2 => exact scan2
  | 3 => exact scan3
  | 4 => exact scan4
  | 5 => exact scan5
  | 6 => exact scan6
  | 7 => exact scan7
  | 8 => exact scan8
  | 9 => exact scan9
  | 10 => exact scan10
  | 11 => exact scan11
  | 12 => exact scan12
  | 13 => exact scan13
  | 14 => exact scan14
  | 15 => exact scan15
  | 16 => exact scan16
  | 17 => exact scan17
  | 18 => exact scan18
  | 19 => exact scan19
  | 20 => exact scan20
  | 21 => exact scan21
  | 22 => exact scan22
  | 23 => exact scan23
  | 24 => exact scan24
  | 25 => exact scan25
  | 26 => exact scan26
  | 27 => exact scan27
  | 28 => exact scan28
  | 29 => exact scan29
  | 30 => exact scan30
  | 31 => exact scan31
  | n + 32 => omega

theorem classified {pc : Nat} (src : inText pc)
    (hit : relevant Facts.lessThanBitOff pc (segWord pc) = true) :
    (pc, segWord pc) ∈ candidateRows := by
  obtain ⟨i, hi, mem⟩ := scanned src hit
  rw [band_eq i hi] at mem
  exact (List.mem_filter.mp mem).1

/-- Every aligned direct branch to the entry in the executable load is one
of the eleven calls. The reverse direction checks the proposed addresses. -/
theorem direct_iff {pc : Nat} :
    (inText pc ∧ direct Facts.lessThanBitOff pc (segWord pc) = true) ↔
      (pc, segWord pc) ∈ calls := by
  constructor
  · rintro ⟨src, hit⟩
    have m := classified src (direct_relevant hit)
    exact List.mem_filter.mpr ⟨m, (row_ok m).2.2.2.2.1.symm.trans hit⟩
  · intro h
    obtain ⟨m, ok⟩ := List.mem_filter.mp h
    exact ⟨(row_ok m).1, (row_ok m).2.2.2.2.1.trans ok⟩

private theorem exclusions : candidateRows.all (fun r =>
    (r.2 &&& 0x1f000000 != 0x10000000 || r.2 >>> 31 == 1) &&
    r.2 &&& 0x3b000000 != 0x18000000 &&
    (r.2 &&& 0x1f000000 != 0x10000000 || pageAdd r)) = true := by decide +kernel

theorem adr_group {pc : Nat} (src : inText pc)
    (grp : segWord pc &&& 0x1f000000 = 0x10000000)
    (hit : (if segWord pc >>> 31 == 1 then pageRef Facts.lessThanBitOff pc (segWord pc)
            else points Facts.lessThanBitOff pc (adrImm (segWord pc)) 0x100000 1) = true) :
    segWord pc >>> 31 = 1 ∧ (pc, segWord pc) ∈ pages := by
  have m := classified src (adr_relevant grp hit)
  have t := List.all_eq_true.mp exclusions _ m
  simp [grp] at t
  exact ⟨t.1.1, List.mem_filter.mpr ⟨m,t.2⟩⟩

theorem no_literal {pc : Nat} (src : inText pc)
    (grp : segWord pc &&& 0x3b000000 = 0x18000000) :
    points Facts.lessThanBitOff pc (segWord pc >>> 5) 0x40000 4 ≠ true := by
  intro hit
  have m := classified src (literal_relevant grp hit)
  have t := List.all_eq_true.mp exclusions _ m
  simp [grp] at t
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
