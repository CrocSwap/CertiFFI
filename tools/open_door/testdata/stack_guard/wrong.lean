import OpenDoor.bytesum.Cert
/-! Wrong statements about the certificate: each must be impossible. -/
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory OpenDoor.bytesum
set_option maxRecDepth 16000
-- a slot out of range, at 0, not a multiple of 8, inside a table
example : guardedSound (2^54) [] = false := by decide +kernel
example : guardedSound 0 [] = false := by decide +kernel
example : guardedSound 0x1ffec [] = false := by decide +kernel
example : guardedSound 0x1ffe8 [⟨0x1ffe0, bytes8 0 ++ bytes8 0⟩] = false := by decide +kernel
example : guardedSound 0x1ffe8 [⟨0x1ffe0, bytes8 0⟩] = true := by decide +kernel
-- a slot inside the function
example : ¬ OutsideCode 0x10000000#64 [⟨0x868, bytes8 0⟩] [code 0x10000000#64] := fun h => by
  have := h _ (List.mem_singleton_self _) _ (List.mem_singleton_self _); revert this; decide +kernel
-- a slot so far away that FileData never holds: the claim alone is empty there, and the certificate is not
example (s : IsaWitness.Std.State) (guard v : BitVec 64) : ¬ FileData s 0 (guardedData 0x10000000#64 (2^56) guard v []) := fun h => by
  exact absurd (h _ (List.mem_cons_self ..)).2.1 (by show ¬ (0 + (0x10000000 + 2^56) + 8 ≤ 2^55); decide)
