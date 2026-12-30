/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.read6
import OpenDoor.read6.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryRest
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.ArrayNumbers
/-! `unsigned read6(const unsigned char *p)`: the number in the first two bytes plus the number in the next four. p may be any address: the two loads are named in `unalignedLoads`, and nothing in the statement asks for a multiple of anything. -/
noncomputable section
namespace OpenDoor.read6
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Interrupt (SpanAt)
open IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.read6

/-! ## The statement -/
/-- Six bytes at x0. `unalignedLoads`: instructions 0 and 1 of the function itself, `ldrh w1, [x0], #2` and `ldr w2, [x0], #4`. -/
abbrev header : Header :=
  { code := code, arrays := [⟨1, .reg 0, .fixed 6, .read⟩], free18 := true, kept := 18, answer := .bits 0 0 32, unalignedLoads := [(0, 0), (0, 1)] }
def allowed (_ : header.Seen) (_ : header.Held) : Prop := True
/-- `numberFrom xs i k`: the number that `k` bytes from place `i` on are, lowest byte first. The sum is taken modulo 2^32, as C does it. -/
def value (_ : header.Seen) (m : header.Held) : End header :=
  .returns ⟨(numberFrom m.arrays.1 0 2).setWidth 32 + numberFrom m.arrays.1 2 4, (), ⟨(), ((), ()), (), (), (), ()⟩, []⟩
theorem sound : header.sound 0 = true := by decide +kernel
/-- The header names the two loads, and no other instruction states less than its full alignment. -/
theorem named : alignedBoth header.unalignedLoads header.unalignedStores header.coded header.arrays (code 0) [] = true := by decide +kernel

/-! ## The proof -/
abbrev row : ArrayArg := ⟨1, .reg 0, .fixed 6, .read⟩
variable {base : BitVec 64} {s : State} {d : BitVec 16} {e : BitVec 32}
theorem half (d : BitVec 16) : IsaWitness.Forms.Impl.LdstKit.loadVal 16 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := Transfer.loadW d (by decide)
theorem word (d : BitVec 32) : IsaWitness.Forms.Impl.LdstKit.loadVal 32 32 false (Sail.BitVec.castWidth d) = d.setWidth 64 := Transfer.loadW d (by decide)
theorem read32 (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) : KitL1.rd32G r g = g[r.toNat].setWidth 32 := by
  rw [WordResult.read g r hr]; exact (BitVec.setWidth_eq_extractLsb' (by decide)).symm
/-- `add w0, w1, w2` -/
theorem sum (g : Vector (BitVec 64) 31) : (AddSubShift.result false false ⟨0, 0, 2, 0, 1, 0⟩ (KitL1.onGpr g)).1 = (g[1].setWidth 32 + g[2].setWidth 32).setWidth 64 := by
  change (ArmFull.Functions.AddWithCarry (KitL1.rd32G 1 g) (AddSubImm.opnd2 false (KitL1.rd32G 2 g <<< (0 : Nat))) (AddSubImm.cin false)).1.setWidth 64 = _
  rw [BitVec.shiftLeft_zero, KitL1.awc_add32, read32 g 1 (by decide), read32 g 2 (by decide)]
  rfl
theorem place0 : baseOf (initial s).g (initial s).sp 0 = row.place.address s + BitVec.ofNat 64 0 := by
  show s.regs.gpr[0] = arg 64 s 0 + BitVec.ofNat 64 0
  rw [arg_64 s 0 (by decide), BitVec.add_zero]
theorem place1 : baseOf (path0.after0 (image base) (initial s) d).g (path0.after0 (image base) (initial s) d).sp 0 = row.place.address s + BitVec.ofNat 64 2 := by
  show ((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 0 (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 2))[0] = _
  rw [Vector.getElem_setIfInBounds_self, place0, BitVec.add_zero]; rfl
/-- The registers after both loads. The two moves of x0 don't matter for the answer, for `add` writes x0 anew. -/
theorem regs1 : (path0.after1 (image base) (initial s) d e).g[1] = d.setWidth 64 ∧ (path0.after1 (image base) (initial s) d e).g[2] = e.setWidth 64 := by
  unfold path0.after1 path0.after0
  simp only [half, word]
  constructor <;> simp
theorem answer : (path0.out (image base) (initial s) d e).g[0] = (d.setWidth 32 + e).setWidth 64 := by
  show ((path0.after1 (image base) (initial s) d e).g.setIfInBounds 0 _)[0] = _
  rw [Vector.getElem_setIfInBounds_self, sum, regs1.1, regs1.2, narrow32]
  congr 2
  exact BitVec.setWidth_setWidth_of_le _ (by decide)
theorem works : ∀ _ : Unit, Load.All .anywhere fun base => WorksJoint header () base allowed (fun _ _ => 0) none (exactly value) := by
  intro _ base page low54
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  have l : Loaded (image base) plan E := l
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, rows, _⟩, _, _, _, _⟩ := prem
  have given : ArrayGiven row E s m.arrays.1 := rows.1
  have six : m.arrays.1.length = 6 := given.count
  have there : (⟨false, row.place.address s, 1 * m.arrays.1.length⟩ : Area) ∈ header.allAreas base s hid 0 m ++ header.errnoArea own :=
    List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  let d := numberFrom m.arrays.1 0 2
  let e := numberFrom m.arrays.1 2 4
  have span0 := given.spanFrom there (i := 0) (k := 2) (by omega)
  have read0 := given.loadFrom (.inl rfl) (i := 0) (k := 2) (by omega)
  have span1 := given.spanFrom there (i := 2) (k := 4) (by omega)
  have read1 := given.loadFrom (.inl rfl) (i := 2) (k := 4) (by omega)
  have kept : ∀ j (hj : j < 31), 18 ≤ j → (path0.out (image base) (initial s) d e).g[j] = s.regs.gpr[j] := by
    intro j hj ge
    show (((((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 0 _).setIfInBounds 2 _).setIfInBounds 0 _).setIfInBounds 0 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  obtain ⟨u, moved, cur, snap, log⟩ := path0.body l good det s _ (initial s) d e (by rw [place0]; exact span0) (by rw [place0]; exact read0)
    (by rw [place1]; exact span1) (by rw [place1]; exact read1) s start (startSnap s)
  refine ofRun l good det (i := 3) moved cur (by decide +kernel) snap log kept fun t snap => ?_
  refine ⟨nofun, _, rfl, nofun, _, _, rfl, snap, fun j hj ge _ => kept j hj ge, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, ?_, trivial, trivial, trivial, trivial⟩
  · show reg 32 (path0.out (image base) (initial s) d e).g 0 = d.setWidth 32 + e
    rw [reg_low _ 0 (by decide) (by decide), answer]
    exact (low32 _).trans (narrow32 _)
  · exact fun q far => rfl
  · exact ⟨trivial, trivial⟩
end OpenDoor.read6
