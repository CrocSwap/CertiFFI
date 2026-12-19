/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0ScopeSecret
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
/-!
# [X] CT0's entry scope at the two witness states (CT0 non-vacuity, part 4)

For the card's CT0 label at entry (phasec `CT0LessThanBit`'s `ltbLab base pa pb sec 0`) with
`base = 0x80`, `pa = 0`, `pb = 0x40` and `sec = secK` (PA `[0x20008, 0x20028)` and
`[0x20048, 0x20068)`, the two objects' limb bytes): `scope_stK` gives the scope `LtbScope … 0`
spelled out (PC at the card, `x0 = pa`, `x1 = pb`, the limb PAs in `sec`, `Debug.Off`,
`Debug.UserCtx`, no FEAT_NMI, `QuietPend`, no FEAT_TME, `BttNotReset`, `EdesrZero`,
`FetchReady` on `¬ sec`, `ProfInv` unfolded) at both states, and `mem_stK_low`: the two states'
memories agree off `sec`. The registers are equal (`regs_stK`) and the draw state too (`stK_choice`,
`stK_occ`); the limbs differ (`limbA_stK`, `limbB_stK`).
-/
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness (stC byteC)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
attribute [local instance] IsaWitness.Std.SveV1.stepSupplier
set_option maxRecDepth 20000

/-- Off `secK` the two states' memories agree. -/
theorem mem_stK_low (k k' : Bool) (p : Nat) (h : ¬ secK p) :
    (stK k).mem.get? p = (stK k').mem.get? p :=
  mem_stK_agree k k' p (by unfold secK at h; omega) (by unfold secK at h; omega)

/-- The EL0 read of VA `i < 0x180` at `stK k` goes to PA `0x20000 + i` (as at `stC`). -/
theorem readPA_stK (k : Bool) (i : Nat) (hi : i < 0x180) (c : Cfg)
    (hc : cfgAt (stK k) (BitVec.ofNat 64 i) = some c) (pa : Nat) (u : Option LeafUpdate)
    (hr : okResult (translate c (memOf (stK k)) ⟨false, true, false, true⟩
      (BitVec.ofNat 64 i)) = some (pa, u)) : pa = 0x20000 + i := by
  rw [cfgAt_stK] at hc
  rw [translate_stK k _ c hc, LtbWitness.mem] at hr
  have hk : LtbWitness.chkC i (cfgAt stC (BitVec.ofNat 64 i)) = true := by
    rw [LtbWitness.cfgAt_low i hi]
    exact List.all_eq_true.mp LtbWitness.chkAll i (List.mem_range.mpr hi)
  rw [hc] at hk
  simp only [LtbWitness.chkC, Bool.and_eq_true] at hk
  obtain ⟨⟨hk, -⟩, -⟩ := hk
  rw [hr] at hk
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  exact hk.1

/-- The limb bytes' EL0 read PAs are secret (phasec `LimbPAs`), for both objects. -/
theorem limbPAs (k : Bool) (p : BitVec 64) (o : Nat) (hp : p = BitVec.ofNat 64 o)
    (ho : o = 0 ∨ o = 0x40) :
    ∀ i, i < 32 → ∀ c, cfgAt (stK k) (p + 8 + BitVec.ofNat 64 i) = some c →
      ∀ pa u, okResult (translate c (memOf (stK k))
        { fetch := false, read := true, write := false, aligned := true }
        (p + 8 + BitVec.ofNat 64 i)) = some (pa, u) → secK pa.toNat := by
  intro i hi c hc pa u hr
  have e : p + 8 + BitVec.ofNat 64 i = BitVec.ofNat 64 (o + 8 + i) := by
    subst hp; rcases ho with rfl | rfl <;> (apply BitVec.eq_of_toNat_eq; simp)
  rw [e] at hc hr
  have h := readPA_stK k (o + 8 + i) (by omega) c hc pa u hr
  subst h
  change secK (0x20000 + (o + 8 + i))
  unfold secK
  omega

private theorem gcsB : featureAt regsK .FEAT_GCS = false := by decide +kernel
private theorem btypeB : regsK.PSTATE.BTYPE = 0#2 := by decide +kernel

/-- `ProfInv` (phasec's scope conjunct, `Forms.TwoRun.ProfInv`) spelled out: BTYPE 0, no GCS. -/
theorem profInv : regsK.PSTATE.BTYPE = 0#2 ∧ featureAt regsK .FEAT_GCS = false := ⟨btypeB, gcsB⟩

/-- **CT0's entry scope at both witness states** (phasec `LtbScope 0x80 0 0x40 secK 0`, spelled
out). -/
theorem scope_stK (k : Bool) :
    (stK k).regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * 0) ∧
    (0 = 0 → (stK k).regs.gpr[0] = 0#64 ∧ (stK k).regs.gpr[1] = 0x40#64) ∧
    (∀ i, i < 32 → ∀ c, cfgAt (stK k) (0#64 + 8 + BitVec.ofNat 64 i) = some c →
      ∀ pa u, okResult (translate c (memOf (stK k))
        { fetch := false, read := true, write := false, aligned := true }
        (0#64 + 8 + BitVec.ofNat 64 i)) = some (pa, u) → secK pa.toNat) ∧
    (∀ i, i < 32 → ∀ c, cfgAt (stK k) (0x40#64 + 8 + BitVec.ofNat 64 i) = some c →
      ∀ pa u, okResult (translate c (memOf (stK k))
        { fetch := false, read := true, write := false, aligned := true }
        (0x40#64 + 8 + BitVec.ofNat 64 i)) = some (pa, u) → secK pa.toNat) ∧
    Debug.Off (stK k) ∧ Debug.UserCtx (stK k) ∧ featureAt (stK k).regs .FEAT_NMI = false ∧
    IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend (stK k).regs ∧
    featureAt (stK k).regs .FEAT_TME = false ∧ BttNotReset (stK k).regs ∧
    IsaWitness.Std.EdesrZero (stK k).regs ∧
    IsaWitness.Release.TwoRun.FetchReady (fun p => ¬ secK p) (stK k) ∧
    ((stK k).regs.PSTATE.BTYPE = 0#2 ∧ featureAt (stK k).regs .FEAT_GCS = false) :=
  ⟨by rw [regs_stK, pc]; rfl, fun _ => ⟨x0, x1⟩,
    limbPAs k 0#64 0 rfl (.inl rfl), limbPAs k 0x40#64 0x40 rfl (.inr rfl),
    off k, user k, noNmi, quiet, noTme, bttNotReset, edesr,
    fetchReady_stK k _ (fun p h => by unfold secK; omega), profInv⟩

/-- **The EL0 view of the card range at `stK k`**: VA `j < 0x180` reads the page's byte `j`, with
the secret limb bytes (`secByte`). -/
theorem readByte_stK (k : Bool) (j : Nat) (hj : j < 0x180) :
    el0ReadByte? (stK k) (BitVec.ofNat 64 j) = some (secByte k j) := by
  have hk : LtbWitness.chkC j (cfgAt stC (BitVec.ofNat 64 j)) = true := by
    rw [LtbWitness.cfgAt_low j hj]
    exact List.all_eq_true.mp LtbWitness.chkAll j (List.mem_range.mpr hj)
  unfold el0ReadByte?
  rw [cfgAt_stK]
  rcases h : cfgAt stC (BitVec.ofNat 64 j) with _ | cc
  · rw [h] at hk; cases hk
  rw [h] at hk
  simp only [LtbWitness.chkC, Bool.and_eq_true] at hk
  obtain ⟨⟨hr, -⟩, -⟩ := hk
  rcases hR : okResult (translate cc byteC ⟨false, true, false, true⟩ (BitVec.ofNat 64 j))
    with _ | ⟨pa, u⟩
  · rw [hR] at hr; cases hr
  rw [hR] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl, rfl⟩ := hr
  have hb := LtbWitness.backed (0x20000 + j) (.inr ⟨by omega, by omega⟩)
  have hpg : byteK k (0x20000 + j) = secByte k j := by
    have h32 : (0x20000 + j) / 4096 = 32 := by omega
    have hmod : (0x20000 + j) % 4096 = j := by omega
    simp only [byteK, h32, hmod, ite_true]
  have hT := translate_stK k (BitVec.ofNat 64 j) cc h ⟨false, true, false, true⟩
  rw [LtbWitness.mem] at hT
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (okResult (translate cc (memOf (stK k)) ⟨false, true, false, true⟩
    (BitVec.ofNat 64 j))).bind _ = _
  rw [hT, hR]
  simp only [Option.bind_some, need, applyUpdate]
  rw [show isMMIO (0x20000 + j) = false from hb.2]
  simp only [Bool.not_false, ite_true, Option.bind_some, lookup,
    (CertiFFI.Card.Tests.State.W11.in_ram (0x20000 + j)).mpr (.inr ⟨by omega, by omega⟩),
    ↓reduceIte, hpg]

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
end
