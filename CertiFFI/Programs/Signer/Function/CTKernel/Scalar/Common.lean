/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Math.Limbs4
public import CertiFFI.Card.Walk.RegionTemplates
public import CertiFFI.Card.Walk.Listing
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Card.Walk.FlagsHi
public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.Subs
public import CertiFFI.Card.Walk.Csel
public import CertiFFI.Card.Walk.LogicalImm
public import CertiFFI.Card.Walk.LogicalShift
public import CertiFFI.Card.Walk.SubShift
public import CertiFFI.Card.Walk.AddSub

/-! Reusable `Region.Contract` single-step lifters, `Continues`/`FormAvoidsOkPL`
dischargers, GPR frame helpers, instruction-value evaluators, and 4-limb memory
predicates for Phase 2 `ct_sc_*` proofs (D2915). -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.Site (el0ReadByte_seeReset)
open KitMem KitL1 S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.modelFacts_ForArch

/-- A 4×64-bit little-endian `Limbs4` value stored at `[ptr .. ptr + 31]` with
two valid `LdpView` pairs (`[ptr..ptr+15]` and `[ptr+16..ptr+31]`). -/
def HasLimbs4 (s : State) (ptr : BitVec 64) (a : Limbs4) : Prop :=
  LineCert.LdpView ptr a.d0 a.d1 (seeReset s) ∧
  LineCert.LdpView (ptr + 16#64) a.d2 a.d3 (seeReset s)

/-- Code image of a generated `Listing.Text` placed at `base`. -/
def CodeAt (E : Env) (base : BitVec 64) (L : Listing.Text) : Prop :=
  ∀ i < L.count, E.code (base + L.entry + BitVec.ofNat 64 (4 * i)) (L.words i)

theorem pcAt_step (base entry : BitVec 64) (i : Nat) :
    (base + entry + BitVec.ofNat 64 (4 * i)) + 4#64 =
      base + entry + BitVec.ofNat 64 (4 * (i + 1)) := by
  bv_omega

/-- Discharge `Continues w` for any concrete non-memory AArch64 word via `Checks.RegChecks.cont`. -/
theorem continues_of_decide (w : BitVec 32)
    (hw : writesOkL (rebuildAvoid ++ btLocs) w = true)
    (hc : ((candidates w).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k => decide (k = .branchTargetException)) = true)
    (hne : w.extractLsb' 12 20 ≠ eretTop) :
    Continues w :=
  RegChecks.cont ⟨hw, hc⟩ rfl hne

/-- Discharge `Continues w` for any concrete load/store AArch64 word via `SvebLdpAvoid.formAvoidsOkPL_mem`. -/
theorem continues_mem_of_decide (w : BitVec 32)
    (hw : writesOkL (rebuildAvoid ++ btLocs) w = true)
    (hb : ((candidates w).all fun f =>
      match fullInventory f with
      | none => true
      | some W => W.effects.calls.all fun k =>
        decide (k = .branchTargetException) || decide (k = .spAlignmentFault) ||
          decide (k = .read) || decide (k = .readP) || decide (k = .write) ||
          decide (k = .writeP) || decide (k = .writePO)) = true)
    (hne : w.extractLsb' 12 20 ≠ eretTop) :
    Continues w :=
  ⟨formAvoidsOkPL_mem hw hb (by decide +kernel), hne⟩

/-- Extract `FormAvoidsOkPL ... rebuildAvoid w` from `Continues w`. -/
theorem avoids_of_continues {w : BitVec 32} (hw : Continues w) :
    FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w :=
  formAvoidsOkPL_append_left hw.av

/-- AAPCS64 frame preserved by leaf functions: `SP_EL0`, `x30` (LR), and callee-saved `x19..x29`. -/
def FramePreserved (g₀ : Vector (BitVec 64) 31) (sp₀ : BitVec 64) (s : State) : Prop :=
  s.regs.SP_EL0 = sp₀ ∧
  (∀ (r : Nat) (hr : r < 31), 19 ≤ r → s.regs.gpr[r]'hr = g₀[r]'hr)

theorem gpr_set_eq {g : Vector (BitVec 64) 31} {d : Nat} {v : BitVec 64} (hd : d < 31) :
    (g.setIfInBounds d v)[d]'hd = v := by
  simp

theorem gpr_set_ne {g : Vector (BitVec 64) 31} {d r : Nat} {v : BitVec 64}
    (hr : r < 31) (hne : r ≠ d) :
    (g.setIfInBounds d v)[r]'hr = g[r]'hr := by
  simp [Ne.symm hne]

theorem framePreserved_set {g₀ : Vector (BitVec 64) 31} {sp₀ : BitVec 64} {s t : State}
    {d : Nat} {v : BitVec 64}
    (hf : FramePreserved g₀ sp₀ s)
    (hsp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hgpr : t.regs.gpr = s.regs.gpr.setIfInBounds d v)
    (hd : d < 19 ∨ d = 31) :
    FramePreserved g₀ sp₀ t := by
  refine ⟨hsp.trans hf.1, fun r hr h19 => ?_⟩
  rw [hgpr, gpr_set_ne hr (by omega)]
  exact hf.2 r hr h19

theorem framePreserved_set2 {g₀ : Vector (BitVec 64) 31} {sp₀ : BitVec 64} {s t : State}
    {d₁ d₂ : Nat} {v₁ v₂ : BitVec 64}
    (hf : FramePreserved g₀ sp₀ s)
    (hsp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hgpr : t.regs.gpr = (s.regs.gpr.setIfInBounds d₁ v₁).setIfInBounds d₂ v₂)
    (hd₁ : d₁ < 19 ∨ d₁ = 31) (hd₂ : d₂ < 19 ∨ d₂ = 31) :
    FramePreserved g₀ sp₀ t := by
  refine ⟨hsp.trans hf.1, fun r hr h19 => ?_⟩
  rw [hgpr, gpr_set_ne hr (by omega), gpr_set_ne hr (by omega)]
  exact hf.2 r hr h19

/-- Transport `LdpView` across any no-write `Region.Run` step whose post-state has an active `Cursor`. -/
theorem ldpView_of_noWrite {E : Env} {s t : State} {va lo hi : BitVec 64} {n : Nat}
    {nextPC : BitVec 64} {nextW : BitVec 32}
    (hv : LineCert.LdpView va lo hi (seeReset s))
    (run : Run E n s t)
    (cur' : Cursor E.code t nextPC nextW)
    (noWrite : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    LineCert.LdpView va lo hi (seeReset t) := by
  refine ⟨cur'.sep, ?_, fun j hj => run.walk.normal (hv.2.2.1 j hj), hv.2.2.2⟩
  intro j hj
  have hlo : (va + BitVec.ofNat 64 j).getLsbD 55 = false := by
    refine (Untagged.of_lt ?_).low
    have hlow := hv.2.2.2
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [el0ReadByte_seeReset, noWrite _ hlo]
  exact hv.2.1 j hj

/-- Transport `HasLimbs4` across any no-write `Region.Run`. -/
theorem hasLimbs4_of_noWrite {E : Env} {s t : State} {ptr : BitVec 64} {a : Limbs4} {n : Nat}
    {nextPC : BitVec 64} {nextW : BitVec 32}
    (ha : HasLimbs4 s ptr a) (run : Run E n s t) (cur' : Cursor E.code t nextPC nextW)
    (noWrite : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    HasLimbs4 t ptr a :=
  ⟨ldpView_of_noWrite ha.1 run cur' noWrite, ldpView_of_noWrite ha.2 run cur' noWrite⟩

/-- Lift `PairResult` (`ldp` signed-offset) into `Region.Run E 1 s t ∧ Region.At E nextPC t`. -/
theorem stepPairLoad {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {x : LdpOffset.Fields} {lo hi : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : PairResult s t x lo hi) (hp : t.regs._PC = nextPC) :
    Run E 1 s t ∧ At E nextPC t :=
  stepNoWrite good mem nextMem atPC cur hw r.cycle hp r.extra r.vec r.frame

/-- Helper to extract `Cursor` from `At E pc s` at a known code word `E.code pc w`. -/
theorem at_cursor {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    (hAt : At E pc s) (mem : E.code pc w)
    (hdet : ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂) :
    s.regs._PC = pc ∧ Cursor E.code s pc w := by
  obtain ⟨hpc, w', mem', cur'⟩ := hAt
  have heq : w' = w := hdet pc w' w mem' mem
  subst heq
  exact ⟨hpc, cur'⟩

/-- Convenience `RegGuard` constructor from `Cursor` and `Continues`. -/
theorem regGuardOfCursor {code : Text} {s : State} {pc : BitVec 64} {w : BitVec 32}
    (cur : Cursor code s pc w)
    (nr : CardNoRetry.NonRaiserWord w = true)
    (hw : Continues w) :
    RegGuard s w :=
  ⟨cur.small, nr, avoids_of_continues hw, cur.bt, cur.sep⟩

/-! ### Instruction-value evaluation lemmas -/

private theorem bit1 (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have h := b.isLt
  cases hn : b.toNat with
  | zero => left; exact BitVec.eq_of_toNat_eq hn
  | succ k => right; exact BitVec.eq_of_toNat_eq (by change b.toNat = 1; omega)

private theorem flagZ (n z c v : BitVec 1) :
    Sail.BitVec.extractLsb (((n +++ z) +++ c) +++ v) 2 2 = z := by
  rcases bit1 n with rfl | rfl <;> rcases bit1 z with rfl | rfl <;>
    rcases bit1 c with rfl | rfl <;> rcases bit1 v with rfl | rfl <;> decide

theorem baseVal_gpr {rn : BitVec 5} (hlt : rn.toNat < 31) (s : State) :
    KitLdpPost.baseVal rn s.regs = s.regs.gpr[rn.toNat]'hlt := by
  simp only [KitLdpPost.baseVal, ite_eq_right (Nat.ne_of_lt hlt),
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    Vector.getElem?_eq_getElem hlt, Option.getD_some]

private theorem rd64_onGpr_proj (s : State) {rn : BitVec 5} (ln : rn.toNat < 31) :
    AddSubShift.rd64 rn (onGpr (gprVec (projRegs s))) = s.regs.gpr[rn.toNat]'ln := by
  simp only [AddSubShift.rd64, onGpr, gprVec, projRegs,
    ite_eq_right (Nat.ne_of_lt ln), Vector.getElem?_eq_getElem ln,
    Vector.getElem_ofFn, Option.getD_some]
  rfl

theorem orrX_val (s : State) (rm rn rd : BitVec 5) (lm : rm.toNat < 31) (ln : rn.toNat < 31) :
    orrValue s ⟨1#1, 0#2, rm, 0#6, rn, rd⟩ =
      s.regs.gpr[rn.toNat]'ln ||| s.regs.gpr[rm.toNat]'lm := by
  unfold orrValue LogicalShift.result LogicalShift.Orr.operands
  simp only [beq_self_eq_true, ↓reduceIte, rd64_onGpr_proj s ln, rd64_onGpr_proj s lm,
    BitVec.toNat_ofNat, Nat.zero_mod, LogicalShift.value, AddSubShift.decShift,
    AddSubImm.opnd2, VariableShift.shift, LogicalImm.applyOp, Bool.false_eq_true]
  change s.regs.gpr[rn.toNat]'ln ||| (s.regs.gpr[rm.toNat]'lm <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero]

theorem subsImm0_z (s : State) (rn rd : BitVec 5) (ln : rn.toNat < 31) :
    Sail.BitVec.extractLsb (addSubImmU true ⟨1#1, rd, rn, 0#12, 0#1⟩ (projRegs s)).2 2 2 =
      if s.regs.gpr[rn.toNat]'ln = 0#64 then 1#1 else 0#1 := by
  have hop : op64U rn (projRegs s) = s.regs.gpr[rn.toNat]'ln := by
    simp only [op64U, projRegs, ln, ↓reduceDIte]; rfl
  unfold addSubImmU
  simp only [↓reduceIte, hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  generalize s.regs.gpr[rn.toNat]'ln = v
  have h0 : Sail.BitVec.zeroExtend (0#12) 64 = 0#64 := rfl
  rw [h0, IsaWitness.ModelIface.KitL1BitsM.awc64_snd, flagZ]
  have hsum : v + ~~~0#64 + (1#1).setWidth 64 = v := by bv_omega
  rw [hsum]
  by_cases hv : v = 0#64
  · subst hv; rfl
  · have nz : ArmFull.Functions.IsZero v = false := by
      change (v == 0#64) = false; exact beq_false_of_ne hv
    rw [nz, ite_eq_right hv]; rfl

theorem csinc_cset_eq (s : State) (hel : s.regs.PSTATE.EL = 0#2) (rd : BitVec 5) :
    selectU true false (Conditional.Csinc.operands ⟨0#1, 31#5, 1#4, 31#5, rd⟩) (projRegs s) =
      if s.regs.PSTATE.Z = 1#1 then 1#64 else 0#64 := by
  unfold selectU Conditional.selectValue holdsU
  simp only [Conditional.Csinc.operands, projRegs, hel, beq_self_eq_true, ↓reduceIte,
    show ((0#1 : BitVec 1) == 1#1) = false by decide, Bool.false_eq_true,
    AddSubShift.rd32, show (31#5 : BitVec 5).toNat = 31 by decide,
    Conditional.alter, Sail.BitVec.zeroExtend]
  rcases bit1 s.regs.PSTATE.Z with h0 | h1
  · rw [h0, Lower.neTaken _ rfl]; decide
  · rw [h1, Lower.neFall _ rfl]; decide

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar
end
