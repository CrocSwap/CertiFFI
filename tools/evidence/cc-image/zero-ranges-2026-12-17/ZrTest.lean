abbrev SegOf (α : Type) := Nat × Nat × Nat × α  -- = CertiFFI.Generic.Abi.SegOf (ImageStored.lean:24)
def loads : List (SegOf (List (List Nat)) × Nat) := [
  ((0x0, 0x11e09c, 0x11e09c, []), 4), ((0x12e0c0, 0x303990, 0x303990, []), 5),
  ((0x441a50, 0x1b130, 0x1b5b0, []), 6), ((0x46cb80, 0x8b14, 0x1406e6d8, []), 6)]
def v2Pool : Nat × Nat := (0x4a0000, 0x14000000)
def bad : Nat × Nat := (0x46cb80, 0x10)
theorem v2Pool_inZeroTail : ∃ s ∈ loads, s.1.1 + s.1.2.1 ≤ v2Pool.1 ∧
    v2Pool.1 + v2Pool.2 ≤ s.1.1 + s.1.2.2.1 ∧ s.2 / 2 % 2 = 1 := by decide +kernel
-- negative control: a range in seg3's FILE part must not decide
example : ¬ (∃ s ∈ loads, s.1.1 + s.1.2.1 ≤ bad.1 ∧
    bad.1 + bad.2 ≤ s.1.1 + s.1.2.2.1 ∧ s.2 / 2 % 2 = 1) := by decide +kernel
#print axioms v2Pool_inZeroTail
