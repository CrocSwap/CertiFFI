/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Abi.Defs.PackedSearch
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
open CertiFFI.Abi.PackedSearch CertiFFI.Programs.Signer.Runtime

def dataBand (i : Nat) : Bool :=
  SignerFacts.lessThanBit.loads.all fun s => check Facts.lessThanBitOff s.1.2.2.2 (16*i) 16

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryBL
