import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts
import CertiFFI.Generic.Card.LessThanBit.View
open CertiFFI.Programs.Signer.Runtime.SignerFacts
-- plant: word 0 of isCanonicalWords with a register bit flipped (0xa940a408 -> 0xa940a409, ldp x9 not x8)
def planted : List Nat := isCanonicalWords.set 0 0xa940a409
example : planted ≠ isCanonicalWords := by decide +kernel
example : ¬ (isCanonical.card.code = planted.flatMap fun w =>
    CertiFFI.Generic.Card.LessThanBit.wordBytes (BitVec.ofNat 32 w)) := by decide +kernel
theorem bytesOk : isCanonical.card.code = isCanonicalWords.flatMap fun w =>
    CertiFFI.Generic.Card.LessThanBit.wordBytes (BitVec.ofNat 32 w) := by decide +kernel
#print axioms bytesOk
