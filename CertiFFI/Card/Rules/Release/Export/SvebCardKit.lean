/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebRegFormStep
public import CertiFFI.Card.Rules.Release.Export.SvebLdpRead
public import CertiFFI.Card.Rules.Release.Export.SvebRetStep
public import CertiFFI.Card.Rules.Release.Export.SvebStepHyps
public import IsaWitness.Forms.Export
public import CertiFFI.Card.Rules.Cycle.Export.ProgramRunUser
public import IsaWitness.ModelIface.Arch.Export.SvebCardVal
/-!
# IsaWitness.Release.Export.SvebCardKit

Generic machinery for straight-line EL0 function cards (D1743: no program names).

* GPR-level step lemmas over `InstrFrame.endFp`: `regForm_gpr` (a register-form step sets one GPR
  from the GPR file), with the per-kind write shapes `logical_hW`/`logical_hWg` (shifted-register
  logical, shift 0), `sub_hWg`, `addAsr_hWg` (ADD with ASR #63), `ubfm_*`/`lsr_wr_gen` (LSR #63 via
  UBFM); `ldp_gpr` (64-bit LDP offset, little-endian through the model's `LdstKit.bigEnd`, value
  binding carried at the reachable states of the read); `normAddr_id` (a branch target below
  2^55 is not normalized). The RET step is `SvebRetArm.ret_gpr_K`.
* Value lemmas: `awc64` (`AddWithCarry` is `x + y + c`), `logical_wr`, `addSub_wr`, `lsr63`,
  `pairRegs_gpr`, `writeX64_gpr`, `rd64_of`, `gpr_of_endAgree`, `gpr_of_projRegs`.
* Re-exports for cards (`kit_*`): `hfw_of_fetch`, `hend_of`, the case-shape lemmas and the
  per-kind program equations, so a card cites only this module. They are aliases (each is proved
  by the original): do not re-prove them.
* Straight-line runs: `InLine`, `LineI`, `lineRank`, `stepSafe_line`, `line_entryToReturn`
  (`stepSafe_line` composed with `stepSplitG` and `entryToReturnG`).
-/

@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
set_option autoImplicit false



theorem writeX64_gpr (d : BitVec 5) (v : BitVec 64) (r : Regs) (hd : d.toNat ≠ 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r).gpr = r.gpr.setIfInBounds d.toNat v :=
        by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  simp [hd]

theorem see_gpr (see : Int) (r : Regs) : (Register.SEE.set see r).gpr = r.gpr := rfl

theorem rd64_of (n : BitVec 5) (r : Regs) (hn : n.toNat < 31) :
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 n r = r.gpr[n.toNat] := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
  simp [Nat.ne_of_lt hn, hn]

theorem see_rd64 (see : Int) (n : BitVec 5) (r : Regs) :
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 n (Register.SEE.set see r) =
        IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 n r := rfl


/-- The general registers avoid the cycle-end footprint. -/
theorem gpr_avoids_endFp (i : Fin 31) :
    ∀ y ∈ InstrFrame.endFp, y.overlaps (Loc.gpr i) = false := by
  revert i; decide

/-- Agreement outside `endFp` fixes the GPR file. -/
theorem gpr_of_endAgree {A B : Regs}
    (h : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] A B) :
    B.gpr = A.gpr := by
  apply Vector.ext
  intro i hi
  have := congrArg (fun q : Regs => q.gpr[i])
    (h _ (gpr_avoids_endFp ⟨i, hi⟩) _ (List.mem_singleton.mpr rfl))
  simpa [Loc.copy] using this.symm

/-- Equal user registers give equal GPR files. -/
theorem gpr_of_projRegs {s t : State} (h : projRegs t = projRegs s) : t.regs.gpr = s.regs.gpr := by
  apply Vector.ext
  intro i hi
  exact congrFun (congrArg UserRegs.gpr h) ⟨i, hi⟩

namespace V
open IsaWitness.Forms.Impl

theorem shift0 {w : Nat} (v : BitVec w) :
    IsaWitness.Forms.Impl.Forms.VariableShift.shift
        (IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2) v 0 = v := by
  simp only [IsaWitness.Forms.Impl.Forms.VariableShift.shift,
      IsaWitness.Forms.Impl.Forms.AddSubShift.decShift]
  change BitVec.shiftLeft v 0 = v
  simp

theorem logical_wr (op : LogicalOp) (inv : Bool) (o :
    IsaWitness.Forms.Impl.Forms.LogicalShift.Operands)
    (h1 : o.sf = 1#1) (h2 : o.shift = 0#2) (h3 : o.imm6 = 0#6) (r : Regs) :
    IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op inv false o r =
      IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 o.Rd
          (IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp op
              (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 o.Rn r)
        (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 inv
            (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 o.Rm r))) r := by
  simp [IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult,
      IsaWitness.Forms.Impl.Forms.LogicalShift.result,
          IsaWitness.Forms.Impl.Forms.LogicalShift.value, h1, h2,
    h3, shift0]


theorem castWidth_toNat {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by
  subst h; simp

theorem awc64 (x y : BitVec 64) (c : BitVec 1) :
    (AddWithCarry x y c).1 = x + y + c.setWidth 64 :=
  IsaWitness.ModelIface.SvebCardVal.awc64 x y c

theorem addSub_wr (op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields) (h1 : x.sf =
    1#1) (r : Regs) :
    IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r =
      IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 x.Rd
          (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn r +
        IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 op
            (IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV
                (IsaWitness.Forms.Impl.Forms.AddSubShift.decShift x.shift)
          (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rm r) x.imm6.toNat) +
        (if op then 1#64 else 0#64)) r := by
  simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult,
      IsaWitness.Forms.Impl.Forms.AddSubShift.result, h1, ite_true, awc64,
    Bool.false_eq_true, ite_false]
  cases op <;> rfl

end V

open IsaWitness.Forms.Impl in
theorem logical_hWg (op : LogicalOp) (inv : Bool) (o :
    IsaWitness.Forms.Impl.Forms.LogicalShift.Operands)
    (h1 : o.sf = 1#1) (h2 : o.shift = 0#2) (h3 : o.imm6 = 0#6) (hd : o.Rd.toNat ≠ 31)
    (hn : o.Rn.toNat < 31) (hm : o.Rm.toNat < 31) (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op inv false o r).gpr =
        r.gpr.setIfInBounds o.Rd.toNat
      (IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp op r.gpr[o.Rn.toNat]
          (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 inv r.gpr[o.Rm.toNat])) := by
  rw [V.logical_wr op inv o h1 h2 h3, writeX64_gpr _ _ _ hd, rd64_of _ _ hn, rd64_of _ _ hm]

open IsaWitness.Forms.Impl in
theorem sub_hWg (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields) (h1 : x.sf = 1#1) (h2 :
    x.shift = 0#2)
    (h3 : x.imm6 = 0#6) (hd : x.Rd.toNat ≠ 31) (hn : x.Rn.toNat < 31) (hm : x.Rm.toNat < 31)
    (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true x r).gpr = r.gpr.setIfInBounds
        x.Rd.toNat
      (r.gpr[x.Rn.toNat] - r.gpr[x.Rm.toNat]) := by
  rw [V.addSub_wr true x h1, writeX64_gpr _ _ _ hd, rd64_of _ _ hn, rd64_of _ _ hm]
  congr 1
  simp only [h2, h3, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, ite_true]
  have : IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV
      (IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2) r.gpr[x.Rm.toNat] (0#6).toNat =
    r.gpr[x.Rm.toNat] := by
    simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV,
        IsaWitness.Forms.Impl.Forms.AddSubShift.decShift]
    change BitVec.shiftLeft _ 0 = _
    simp
  rw [this]
  bv_omega

open IsaWitness.Forms.Impl in
theorem addAsr_hWg (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields) (h1 : x.sf = 1#1) (h2 :
    x.shift = 2#2)
    (h3 : x.imm6 = 63#6) (hd : x.Rd.toNat ≠ 31) (hn : x.Rn.toNat < 31) (hm : x.Rm.toNat < 31)
    (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false x r).gpr = r.gpr.setIfInBounds
        x.Rd.toNat
      (r.gpr[x.Rn.toNat] + r.gpr[x.Rm.toNat].sshiftRight 63) := by
  rw [V.addSub_wr false x h1, writeX64_gpr _ _ _ hd, rd64_of _ _ hn, rd64_of _ _ hm]
  congr 1
  simp only [h2, h3, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, Bool.false_eq_true, ite_false]
  have : IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV
      (IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 2#2) r.gpr[x.Rm.toNat] (63#6).toNat =
    r.gpr[x.Rm.toNat].sshiftRight 63 := rfl
  rw [this]
  simp

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- A register-form step whose write sets one GPR from the GPR file: the next GPR file. -/
theorem regForm_gpr
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (d : Nat) (F : Vector (BitVec 64) 31 → BitVec 64)
    (hWg : ∀ r : Regs, (Wr r).gpr = r.gpr.setIfInBounds d (F r.gpr))
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds d (F s.regs.gpr) := by
  obtain ⟨sExec, hp, hpc, hm, ha⟩ := regForm_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw
    f D hdata hcf see ks sites Wr fp x hx hprog hbti hW InstrFrame.endFp hend
  refine ⟨sExec, hp, hpc, hm, ?_⟩
  rw [gpr_of_endAgree ha, hWg, see_gpr, gpr_of_projRegs hp]

theorem writeX64_hW (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r)._PC = r._PC ∧
      Register.__BranchTaken.get (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r) =
        Register.__BranchTaken.get r ∧
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r).PSTATE.EL = r.PSTATE.EL := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem logical_hW (op : LogicalOp) (inv : Bool) (o :
    IsaWitness.Forms.Impl.Forms.LogicalShift.Operands)
    (h1 : o.sf = 1#1) (h2 : o.shift = 0#2) (h3 : o.imm6 = 0#6) (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op inv false o r)._PC = r._PC ∧
      Register.__BranchTaken.get (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op inv false
          o r) =
        Register.__BranchTaken.get r ∧
      (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op inv false o r).PSTATE.EL =
        r.PSTATE.EL := by
  rw [V.logical_wr op inv o h1 h2 h3]; exact writeX64_hW _ _ _

theorem addSub_hW (op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields) (h1 : x.sf = 1#1)
    (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r)._PC = r._PC ∧
      Register.__BranchTaken.get (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r)
          =
        Register.__BranchTaken.get r ∧
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r).PSTATE.EL =
        r.PSTATE.EL := by
  rw [V.addSub_wr op x h1]; exact writeX64_hW _ _ _


namespace U

theorem castWidth_toNat0' {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by subst h; simp

def ux : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 63#6, 63#6, 8#5, 0#5⟩

theorem ux_masks : (IsaWitness.Forms.Impl.Forms.Bitfield.masks ux).map
    (fun p => (p.1.toNat, p.2.toNat)) = some (2 ^ 64 - 1, 1) := by
  decide +kernel

theorem lsr63 (dst v : BitVec 64) :
    IsaWitness.Forms.Impl.Forms.Bitfield.result false true dst v 63 63 (BitVec.allOnes 64) 1#64 =
      v >>> 63 := by
  simp only [IsaWitness.Forms.Impl.Forms.Bitfield.result, Bool.false_eq_true, ite_false, ite_true]
  rw [IsaWitness.ModelIface.SvebCardVal.ror63]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_allOnes,
    BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_one]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [h0]
    exact BitVec.getLsbD_of_ge v _ (by omega)

open IsaWitness.Forms.Impl in
theorem lsr_wr_gen (n : Nat) (hn : n = 64) (wm tm : BitVec n) (hw : wm.toNat = 2 ^ 64 - 1)
    (ht : tm.toNat = 1) (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.Bitfield.writeResult false true ux wm tm r).gpr =
        r.gpr.setIfInBounds 0 (r.gpr[8] >>> 63) := by
  subst hn
  have hw' : wm = BitVec.allOnes 64 := by apply BitVec.eq_of_toNat_eq; rw [hw]; simp
  have ht' : tm = 1#64 := by apply BitVec.eq_of_toNat_eq; rw [ht]; rfl
  subst hw' ht'
  have hop : ∀ (q : BitVec 5) (hq : q.toNat < 31), IsaWitness.Forms.Impl.Forms.LogicalImm.operand
      64 q r = r.gpr[q.toNat]'hq := by
    intro q hq
    simp only [IsaWitness.Forms.Impl.Forms.LogicalImm.operand, ite_true]
    apply BitVec.eq_of_toNat_eq
    rw [castWidth_toNat0' _ rfl]
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    simp [Nat.ne_of_lt hq, hq]
  unfold IsaWitness.Forms.Impl.Forms.Bitfield.writeResult
      IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  simp only [ux]
  rw [hop 8#5 (by decide)]
  have h63 : (63#6).toNat = 63 := rfl
  rw [h63, lsr63]
  have h0 : (0#5).toNat = 0 := rfl
  have hz : ∀ y : BitVec 64, Sail.BitVec.zeroExtend y 64 = y :=
    IsaWitness.ModelIface.SvebCardVal.zeroExtend64
  simp only [h0, hz]
  rfl

end U

open IsaWitness.Forms.Impl in
theorem ubfm_masks_get (hm : (Forms.Bitfield.masks U.ux).isSome = true) :
    ((Forms.Bitfield.masks U.ux).get hm).1.toNat = 2 ^ 64 - 1 ∧
      ((Forms.Bitfield.masks U.ux).get hm).2.toNat = 1 := by
  have h := U.ux_masks
  revert hm h
  cases Forms.Bitfield.masks U.ux with
  | none => intro hm; simp at hm
  | some p => intro _ h; simp at h; exact ⟨h.1, h.2⟩

open IsaWitness.Forms.Impl in
theorem ubfm_hW (wm tm : BitVec (Forms.LogicalImm.width U.ux)) (r : Regs) :
    (Forms.Bitfield.writeResult false true U.ux wm tm r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.Bitfield.writeResult false true U.ux wm tm r) =
        Register.__BranchTaken.get r ∧
      (Forms.Bitfield.writeResult false true U.ux wm tm r).PSTATE.EL = r.PSTATE.EL := by
  unfold Forms.Bitfield.writeResult; exact writeX64_hW _ _ _

namespace P
open CertiFFI.Card.Rules.Release.Export.SvebM1b

theorem pbytes2_64 : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := by decide +kernel

theorem castWidth_toNatP {n m : Nat} (x : BitVec n) (h : n = m) :
    (Sail.BitVec.castWidth (m := m) x).toNat = x.toNat := by subst h; simp

theorem halves_le (w : BitVec 128) :
    (IsaWitness.Forms.Impl.LdstKit.halves 64 false w).1 = w.extractLsb' 0 64 ∧
    (IsaWitness.Forms.Impl.LdstKit.halves 64 false w).2 = w.extractLsb' 64 64 := by
  simp only [IsaWitness.Forms.Impl.LdstKit.halves, Bool.false_eq_true, ite_false]
  constructor <;> apply BitVec.eq_of_toNat_eq
  all_goals
    rw [castWidth_toNatP _ (by decide)]
    simp only [BitVec.extractLsb'_toNat]
    rfl

/-- An LDP pair write (little-endian, unsigned, both registers real and distinct) sets the GPR
file: the low 64 bits to `Rt`, the high 64 bits to `Rt2`. -/
theorem pairRegs_gpr (Rt Rt2 : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8))
    (r : Regs) (hbe : IsaWitness.Forms.Impl.LdstKit.bigEnd r = false)
    (h1 : Rt.toNat ≠ 31) (h2 : Rt2.toNat ≠ 31) :
    (pairRegs Rt Rt2 v r).gpr = (r.gpr.setIfInBounds Rt.toNat (v.extractLsb' 0 64)).setIfInBounds
      Rt2.toNat (v.extractLsb' 64 64) := by
  have hw : ∀ (d : BitVec 5) (x : BitVec 64) (q : Regs), d.toNat ≠ 31 →
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x q).gpr = q.gpr.setIfInBounds d.toNat x
          := by
    intro d x q hd
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    simp [hd]
  have hp : ∀ x : BitVec 64, IsaWitness.Forms.Impl.LdstKit.pval false x = x := by
    intro x
    simp only [IsaWitness.Forms.Impl.LdstKit.pval, Bool.false_eq_true, ite_false]
    exact IsaWitness.ModelIface.SvebCardVal.zeroExtend64 x
  have hc : ∀ i : Nat, (BitVec.castWidth (m := 2 * 64) v).extractLsb' i 64 = v.extractLsb' i 64 :=
      by
    intro i
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat]
    rw [castWidth_toNatP _ (by decide)]
  have hs : ∀ q : Regs, (IsaWitness.Forms.Impl.LdstKit.speGPR q).gpr = q.gpr := fun _ => rfl
  unfold pairRegs
  simp only [hbe, (halves_le _).1, (halves_le _).2, hc, hp]
  split <;> simp only [hs, hw _ _ _ h1, hw _ _ _ h2]

end P

/-- An LDP (offset, 64-bit, little-endian) step: planned read, PC+4, the pair write. -/
theorem ldp_gpr
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (hx :
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31) (lo hi : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
                s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      PlannedReadPost st (s.regs.gpr[x.Rn.toNat]'(by omega) +
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 ∧ t.mem = t1.mem ∧
      t.regs._PC = s.regs._PC + 4#64 ∧
      t.regs.gpr = (s.regs.gpr.setIfInBounds x.Rt.toNat lo).setIfInBounds x.Rt2.toNat hi := by
  obtain ⟨sExec, st, t1, v, hp, est, mst, ⟨hPv, hbe, hlo, hhi⟩, hmt, hpc, ha⟩ :=
    ldp_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hRn hpure
      (fun v st t => PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs
          + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hl, hbe, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hl, fun st D e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs := by rw [e]; rfl
        rw [← hva]
        have hc' := hc st D e m
        rw [← hva] at hc'
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run hc'
        exact ⟨v, t, hrun, hpost, by rw [e]; exact hbe, hbind st t v e m (hva ▸ hpost)⟩)
      (fun v st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hg : sExec.regs.gpr = s.regs.gpr := gpr_of_projRegs hp
  have hrn : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs = s.regs.gpr[x.Rn.toNat]'(by
      omega) := by
    rw [est, see_rd64, rd64_of _ _ (by omega)]
    simp only [hg]
  refine ⟨st, t1, v, hrn ▸ hPv, hmt, hpc, ?_⟩
  rw [gpr_of_endAgree ha, P.pairRegs_gpr _ _ _ _ (hPv.1 ▸ hbe) hRt hRt2, hPv.1, est, see_gpr, hg,
    hlo, hhi]

theorem normAddr_id (r : Regs) (v : BitVec 64) (h : v.toNat < 2 ^ 55) :
    IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress r v = v := by
  unfold IsaWitness.Forms.Impl.Forms.Branch.normalizedAddress
  have hb : IsaWitness.Std.Regime.bit55 v = false := by
    simp only [IsaWitness.Std.Regime.bit55]
    rw [IsaWitness.ModelIface.SvebCardVal.access55 v h]
    decide
  split
  · rw [hb]; simp only [Bool.false_eq_true, ite_false]
    exact IsaWitness.ModelIface.SvebCardVal.zeroExtend_low55 v h
  · rfl

/-- The region of an `n`-instruction straight-line body at `base`. -/
def InLine (base : BitVec 64) (n : Nat) (pc : BitVec 64) : Prop :=
  ∃ k, k < n ∧ pc = base + BitVec.ofNat 64 (4 * k)

/-- The straight-line invariant: at index `k` the body invariant, at `ret` the final one. -/
def LineI (base : BitVec 64) (n : Nat) (ret : BitVec 64) (Inv : Nat → State → Prop)
    (Fin : State → Prop) (pc : BitVec 64) (s : State) : Prop :=
  (∃ k, k < n ∧ pc = base + BitVec.ofNat 64 (4 * k) ∧ Inv k s) ∨ (pc = ret ∧ Fin s)

/-- The rank: instructions left. -/
def lineRank (base : BitVec 64) (n : Nat) (pc : BitVec 64) (_ : State) : Nat :=
  n - (pc - base).toNat / 4

theorem idx_of {base : BitVec 64} {n k : Nat} (hn : 4 * n < 2 ^ 64) (hk : k < n) :
    (base + BitVec.ofNat 64 (4 * k) - base).toNat / 4 = k := by
  have : base + BitVec.ofNat 64 (4 * k) - base = BitVec.ofNat 64 (4 * k) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [this]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- **Straight-line step safety.** Each body step from index `k` reaches index `k + 1` (or, from
the last index, `ret` with the final invariant), and `ret` is outside the body. -/
theorem stepSafe_line (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (hn : 4 * n < 2 ^ 64) (hn0 : 0 < n)
    (hout : ¬ InLine base n ret)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) :
    StepSafeG step (LineI base n ret Inv Fin) (InLine base n) (lineRank base n) ret := by
  intro pc s t hin hpc hI hst
  rcases hI with ⟨k, hk, hpck, hinv⟩ | ⟨hr, _⟩
  · subst hpck
    by_cases hlk : k + 1 < n
    · obtain ⟨htp, hti⟩ := hbody k s t hlk hpc hinv hst
      refine ⟨Or.inl ⟨k + 1, hlk, htp, hti⟩, Or.inr ⟨⟨k + 1, hlk, htp⟩, ?_⟩⟩
      simp only [lineRank, htp, idx_of hn hlk, idx_of hn hk]
      omega
    · have hk1 : k = n - 1 := by omega
      subst hk1
      obtain ⟨htp, htf⟩ := hlast s t hpc hinv hst
      exact ⟨Or.inr ⟨htp, htf⟩, Or.inl htp⟩
  · exact absurd (hr ▸ hin) hout

/-- **Straight-line entry to return.** From index 0 with `Inv 0` and the oracle `Q`, a run
reaches `ret` with `Fin` and `Q`. -/
theorem line_entryToReturn (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop)
    (hn : 4 * n < 2 ^ 64) (hn0 : 0 < n) (hout : ¬ InLine base n ret)
    (hbody : ∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t)
    (hlast : ∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t)
    (hprog : StepProgG step (LineI base n ret Inv Fin) (InLine base n) Q)
    (hkeep : OracleKeptG step Q)
    (s : State) (hpc : s.regs._PC = base) (h0 : Inv 0 s) (hq : Q s) :
    ∃ m t, RunG step m s t ∧ t.regs._PC = ret ∧ Fin t ∧ Q t := by
  have hs : InLine base n s.regs._PC := ⟨0, hn0, by simp [hpc]⟩
  have hI : LineI base n ret Inv Fin s.regs._PC s := Or.inl ⟨0, hn0, by simp [hpc], h0⟩
  obtain ⟨m, t, hrun, hret, hIt, hqt⟩ := entryToReturnG step _ (InLine base n) (lineRank base n)
    ret s (stepSplitG step _ _ _ ret Q
      (stepSafe_line step base ret n Inv Fin hn hn0 hout hbody hlast) hprog hkeep) hs ⟨hI, hq⟩
  refine ⟨m, t, hrun, hret, ?_, hqt⟩
  rcases hIt with ⟨k, hk, hpk, _⟩ | ⟨_, hf⟩
  · exact absurd ⟨k, hk, hret ▸ hpk⟩ hout
  · exact hf



/-! ## Re-exports for cards (G2: a card cites only card-interface modules) -/

/-- `hfw_of_fetch`, re-exported for cards. -/
theorem kit_hfw_of_fetch {s sF0 : State} {w : BitVec 32}
    (hf : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF0) :
    ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w :=
  hfw_of_fetch hf

section KitHend
variable {canon : InventoryWitnesses} [IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

/-- `hend_of`, re-exported for cards. -/
theorem kit_hend_of {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s)
    (hrun : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs :=
  hend_of H hcs hWR hRS hrun

end KitHend

/-- `btiCases_shape`, re-exported for cards. -/
theorem kit_btiCases_shape {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int)
    (ks : List Nat) (x : F) (sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (he : E.prog x = regProg sites Wr fp) (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases E see ks,
      RegShape see ks sites Wr fp (c.prog real x) :=
  btiCases_shape E see ks x sites Wr fp he real

/-- `guardedCases_shape`, re-exported for cards. -/
theorem kit_guardedCases_shape {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F)
    (reject : F → Bool) (see : Int) (ks : List Nat) (x : F) (hr : reject x = false)
    (sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (he : E.prog x = regProg sites Wr fp) (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.GuardedBtiStep.cases E reject see ks,
      RegShape see ks sites Wr fp (c.prog real x) :=
  guardedCases_shape E reject see ks x hr sites Wr fp he real

/-- `logical_prog`, re-exported for cards. -/
theorem kit_logical_prog {F : Type} (op : LogicalOp) (invert flags : Bool)
    (operands : F → IsaWitness.Forms.Impl.Forms.LogicalShift.Operands) (x : F)
    (hbad : IsaWitness.Forms.Impl.Forms.LogicalShift.bad (operands x) = false) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec op invert flags operands).prog x =
      regProg [3957]
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op invert flags (operands x))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint flags (operands x)) :=
  logical_prog op invert flags operands x hbad

/-- `addSub_prog`, re-exported for cards. -/
theorem kit_addSub_prog (S op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (hbad : IsaWitness.Forms.Impl.Forms.AddSubShift.bad x = false) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.execSpec S op).prog x =
      regProg [3918, 3919, 3920] (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult S op x)
        (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint S x) :=
  addSub_prog S op x hbad

/-- `bitfield_prog`, re-exported for cards. -/
theorem kit_bitfield_prog (extend inzero : Bool)
    (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields)
    (hw : IsaWitness.Forms.Impl.Forms.Bitfield.wrongFields x = false)
    (hm : (IsaWitness.Forms.Impl.Forms.Bitfield.masks x).isSome = true) :
    (IsaWitness.Forms.Impl.Forms.Bitfield.execSpec extend inzero).prog x =
      regProg []
        (IsaWitness.Forms.Impl.Forms.Bitfield.writeResult extend inzero x
          ((IsaWitness.Forms.Impl.Forms.Bitfield.masks x).get hm).1
          ((IsaWitness.Forms.Impl.Forms.Bitfield.masks x).get hm).2)
        (IsaWitness.Forms.Impl.Forms.Bitfield.footprint x) :=
  bitfield_prog extend inzero x hw hm

end CertiFFI.Card.Rules.Release.Export.SvebM1b
