/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.NoCopy
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data00
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data01
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data02
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data03
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data04
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data05
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data06
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data07
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data08
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data09
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data10
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data11
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data12
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data13
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data14
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL.Data15

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Abi.PackedSearch CertiFFI.Programs.Signer.Runtime
set_option autoImplicit false

private theorem checked (i : Nat) (h : i < 64) : dataBand i = true := by
  match i with
  | 0 => exact data0
  | 1 => exact data1
  | 2 => exact data2
  | 3 => exact data3
  | 4 => exact data4
  | 5 => exact data5
  | 6 => exact data6
  | 7 => exact data7
  | 8 => exact data8
  | 9 => exact data9
  | 10 => exact data10
  | 11 => exact data11
  | 12 => exact data12
  | 13 => exact data13
  | 14 => exact data14
  | 15 => exact data15
  | 16 => exact data16
  | 17 => exact data17
  | 18 => exact data18
  | 19 => exact data19
  | 20 => exact data20
  | 21 => exact data21
  | 22 => exact data22
  | 23 => exact data23
  | 24 => exact data24
  | 25 => exact data25
  | 26 => exact data26
  | 27 => exact data27
  | 28 => exact data28
  | 29 => exact data29
  | 30 => exact data30
  | 31 => exact data31
  | 32 => exact data32
  | 33 => exact data33
  | 34 => exact data34
  | 35 => exact data35
  | 36 => exact data36
  | 37 => exact data37
  | 38 => exact data38
  | 39 => exact data39
  | 40 => exact data40
  | 41 => exact data41
  | 42 => exact data42
  | 43 => exact data43
  | 44 => exact data44
  | 45 => exact data45
  | 46 => exact data46
  | 47 => exact data47
  | 48 => exact data48
  | 49 => exact data49
  | 50 => exact data50
  | 51 => exact data51
  | 52 => exact data52
  | 53 => exact data53
  | 54 => exact data54
  | 55 => exact data55
  | 56 => exact data56
  | 57 => exact data57
  | 58 => exact data58
  | 59 => exact data59
  | 60 => exact data60
  | 61 => exact data61
  | 62 => exact data62
  | 63 => exact data63
  | n + 64 => omega

/-- No stored 64-bit copy of the entry offset at any byte position of any
of the four PT_LOADs, including unaligned fields. This covers loaded RELA
addend slots. It says nothing about computed values or runtime stores. -/
theorem no_copy {seg : CertiFFI.Abi.SegOf (List (List Nat)) × Nat}
    (loaded : seg ∈ SignerFacts.lessThanBit.loads) {j : Nat} (hj : j < seg.1.2.1) :
    window seg.1.2.2.2 (j/4096) (j%4096/32) (j%32) ≠ Facts.lessThanBitOff :=
  checked_no_copy checked loaded hj
end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
