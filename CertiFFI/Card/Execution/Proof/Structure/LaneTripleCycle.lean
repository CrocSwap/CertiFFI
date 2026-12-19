/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Structure.LaneTripleStart
public import IsaWitness.Cycle.Export.UserSimdStructL5A
public import CertiFFI.Card.Execution.Proof.Lanes.StructureEntrySimdStruct
public import IsaWitness.Cycle.Export.UserSimdStructL5AP6
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L5D (`M3` A40): `LaneTripleCycle` — D393 LD3 EC=0x24 outcome & `ld3Count` lower bound

Combines `LaneTripleImage` + `LaneTripleStart` + `L5A`:
- Universal EC=0x24 bound (`LaneTripleOutcome s t ∧ LaneAgree [0, 1] (projRegs s) (projRegs t)`)
  for any execution fetching `tripleWord`.
- Tightness / refutation witnesses: when `V0` and `V1` low 64-bit lanes are overwritten with `0#64`
  on the `PC=0, X1=0xff0` LD3 image, `lo0 ≠ 0 ∨ lo1 ≠ 0` refutes `EntryOffsetFP` (forcing
  `StructureEntry`), and `lo1 ≠ 0` refutes `LaneAgree [0]` (strictly wider than LD2).
- `ld3Count` `2^128`-element fiber injection: `BitVec 64 × BitVec 64 ↪ UserRegs` of distinct start
  projections all agreeing with the single zero-overwritten end state outside `[0, 1]`.
-/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User.Lanes

open CertiFFI.Card.Execution.Proof.Lanes
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Structure
namespace CertiFFI.Card.Execution.Proof.Structure
set_option autoImplicit false

/-- Universal EC=0x24 LD3 cycle bound for any execution fetching `tripleWord`:
produces `LaneTripleOutcome s t`, `LaneAgree [0, 1] (projRegs s) (projRegs t)`, and
`EntryHostPC s t`. -/
theorem laneTriple_cycle_universal {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} (h : (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t)
    (hword : ∀ f x dr w, ReachExec s f x dr w → cycleA64Word s = some w)
    (obs : cycleA64Word s = some tripleWord)
    (nz : t.regs.PSTATE.EL ≠ 0#2)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    LaneTripleOutcome s t ∧ LaneAgree [0, 1] (projRegs s) (projRegs t) ∧ EntryHostPC s t := by
  refine ⟨⟨nz, ec⟩, ?_, h.2⟩
  rcases h.1 with exactExit | split
  · exact LaneAgree.of_eq (EntryOffsetFP.exact24 exactExit ec)
  · have hsched : structureTargets tripleWord = laneTargets 3 (0 : Fin 32) := by
      rw [tripleWord_schedule]; rfl
    exact split.prefixTargets hword obs (n := 2) hsched

private theorem append_lo64_ne {hi a b : BitVec 64} (hne : a ≠ b) :
    (hi +++ a : BitVec 128) ≠ hi +++ b := by
  intro heq
  apply hne
  ext i hlt
  have e := congrArg (fun x : BitVec (64 + 64) => x.getLsbD i) heq
  simp only [BitVec.getLsbD_append, hlt, ↓reduceIte] at e
  exact e

/-- Overwriting `V0` and `V1` low 64-bit lanes with `0#64` at an EC=0x24 abort refutes
`EntryOffsetFP` whenever `lo0 ≠ 0#64 ∨ lo1 ≠ 0#64`. -/
theorem laneTriple_refutes_entryOffsetFP {base t : State} {hi0 hi1 lo0 lo1 : BitVec 64}
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24)
    (ht0 : (projRegs t).vlow 0 = hi0 +++ 0#64)
    (ht1 : (projRegs t).vlow 1 = hi1 +++ 0#64)
    (hne : lo0 ≠ 0#64 ∨ lo1 ≠ 0#64) :
    ¬ EntryOffsetFP (tripleStartLo64 base hi0 hi1 lo0 lo1) t := by
  rcases hne with h0 | h1
  · apply not_entryOffsetFP_of_vlow_ne (i := 0) ec
    rw [ht0, tripleStartLo64, tripleStart_vlow0]
    exact (append_lo64_ne h0).symm
  · apply not_entryOffsetFP_of_vlow_ne (i := 1) ec
    rw [ht1, tripleStartLo64, tripleStart_vlow1]
    exact (append_lo64_ne h1).symm

/-- Overwriting `V1` low 64-bit lane with `0#64` refutes `LaneAgree [0]` whenever `lo1 ≠ 0#64`,
showing LD3 strictly exceeds the single-register LD2 bound `[0]`. -/
theorem laneTriple_refutes_laneAgree0 {base t : State} {hi0 hi1 lo0 lo1 : BitVec 64}
    (ht1 : (projRegs t).vlow 1 = hi1 +++ 0#64) (h1 : lo1 ≠ 0#64) :
    ¬ LaneAgree [0] (projRegs (tripleStartLo64 base hi0 hi1 lo0 lo1)) (projRegs t) := by
  intro hag
  have eq1 := hag.2 1 (by decide)
  rw [ht1, tripleStartLo64, tripleStart_vlow1] at eq1
  exact append_lo64_ne h1 eq1

/-- Under `EntryOffsetFP ∨ StructureEntry`, any nonzero `lo0` or `lo1` overwritten to zero at
EC=0x24 forces the `StructureEntry` branch. -/
theorem laneTriple_forces_structureEntry {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {base t : State} {hi0 hi1 lo0 lo1 : BitVec 64}
    (h : EntryOffsetFP (tripleStartLo64 base hi0 hi1 lo0 lo1) t ∨
      StructureEntry real inv (tripleStartLo64 base hi0 hi1 lo0 lo1) t)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24)
    (ht0 : (projRegs t).vlow 0 = hi0 +++ 0#64)
    (ht1 : (projRegs t).vlow 1 = hi1 +++ 0#64)
    (hne : lo0 ≠ 0#64 ∨ lo1 ≠ 0#64) :
    StructureEntry real inv (tripleStartLo64 base hi0 hi1 lo0 lo1) t := by
  rcases h with exactExit | split
  · exact (laneTriple_refutes_entryOffsetFP ec ht0 ht1 hne exactExit).elim
  · exact split

/-- **D393 `ld3Count` `2^128`-fiber lower bound**: for any end state `t` agreeing with `base`
outside `[0, 1]`, there is an injective map `BitVec 64 × BitVec 64 ↪ UserRegs` of `2^128`
distinct LD3 start projections all satisfying `LaneAgree [0, 1]` with `projRegs t`. -/
theorem laneTriple_ld3Count_fiber {base t : State} (hi0 hi1 : BitVec 64)
    (hbase : LaneAgree [0, 1] (projRegs base) (projRegs t)) :
    ∃ f : BitVec 64 × BitVec 64 → UserRegs,
      Function.Injective f ∧ ∀ p, LaneAgree [0, 1] (f p) (projRegs t) := by
  refine ⟨fun p => projRegs (tripleStartLo64 base hi0 hi1 p.1 p.2),
    tripleStartLo64_projRegs_inj base hi0 hi1, ?_⟩
  intro ⟨lo0, lo1⟩
  refine ⟨?_, ?_⟩
  · exact hbase.1
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    dsimp only [tripleStartLo64]
    rw [tripleStart_vlow_other base (hi0 +++ lo0) (hi1 +++ lo1) hj.1 hj.2]
    exact hbase.2 j (by simp [hj.1, hj.2])

/-- Concrete 3-lane LD3 read-order instantiation at `X1 = 0xff0#64` (`0xff0 -> 0xff8 -> 0x1000`). -/
theorem laneTriple_readOrder_0xff0 {acc : AccessDescriptor} {tail : Prog} {s t : State}
    {err : Sail.Error exception} (b0 : BitVec 64) (u0 v0 : State)
    (hRead0 : ArmFull.Functions.Mem_read 0xff0#64 8 acc s = .ok b0 u0)
    (hWrite0 : (SimdReg.writeV 0 (fun _ =>
      structureElemPut dbl 0 (SimdReg.readV 0 128 s.regs) b0)).run u0 = .ok () v0)
    (hSecond : (∃ b u, ArmFull.Functions.Mem_read 0xff8#64 8 acc v0 = .ok b u ∧
        u.regs = v0.regs) ∨
      (∃ u, ArmFull.Functions.Mem_read 0xff8#64 8 acc v0 =
        .error (.User (.Error_ExceptionTaken ())) u ∧ projRegs u = projRegs v0))
    (hwRet1 : ∀ (b : BitVec 64) (u : State),
      ∃ v, (SimdReg.writeV 1 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV 1 128 v0.regs) b)).run u = .ok () v)
    (hwRet2 : ∀ (v : State) (b : BitVec 64) (u : State),
      ∃ w, (SimdReg.writeV 2 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV 2 128 v.regs) b)).run u = .ok () w)
    (hTail : ∀ w, ∃ z, tail.run w = .ok () z)
    (hChanged1 : (projRegs t).vlow 1 ≠ (projRegs v0).vlow 1)
    (hErr : (loadStructureLane dbl 0 0 0xff0#64 acc
      (loadStructureLane dbl 0 1 0xff8#64 acc
        (loadStructureLane dbl 0 2 0x1000#64 acc tail))).run s = .error err t) :
    ∃ (b1 : BitVec 64) (u1 v1 : State),
      ArmFull.Functions.Mem_read 0xff8#64 8 acc v0 = .ok b1 u1 ∧ u1.regs = v0.regs ∧
      (SimdReg.writeV 1 (fun _ =>
        structureElemPut dbl 0 (SimdReg.readV 1 128 v0.regs) b1)).run u1 = .ok () v1 ∧
      ArmFull.Functions.Mem_read 0x1000#64 8 acc v1 = .error err t := by
  have h1 : (0xff0#64 : BitVec 64) + 8#64 = 0xff8#64 := ld3Split_addr_step1
  have h2 : (0xff0#64 : BitVec 64) + 8#64 + 8#64 = 0x1000#64 := by decide
  rw [← h2, ← h1] at hErr ⊢
  rw [← h1] at hSecond
  exact structureReadOrder_three b0 u0 v0 hRead0 hWrite0 hSecond hwRet1 hwRet2 hTail hChanged1 hErr

end CertiFFI.Card.Execution.Proof.Structure
