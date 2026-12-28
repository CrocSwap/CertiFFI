/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import IsaWitness.Release.Export.TwoRunWalkSlice
import Init.Data.Rat.Lemmas

/-! `UDIV` and `SDIV`. The Arm model divides rational numbers and rounds towards zero. The value here is
the division of `BitVec`, and `result_eq` proves that the two agree on every input. A division by 0 gives 0,
and the smallest number divided by -1 gives itself: neither is an exception on Arm. -/
open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S flagWrite_hW gprVec hWf_keep hWg_of_gpr rd32G rd64G userNZCV writeX64_gprA writeX64_kept)
open IsaWitness.Release.Export.SvebM1b (RegShape btiCases_shape regProg)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Divide
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine IsaWitness.Forms.Impl
open KitL1
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- One division, of any width. -/
def div (unsigned : Bool) {w : Nat} (a b : BitVec w) : BitVec w :=
  if unsigned then a / b else a.sdiv b

/-- The value that `UDIV` or `SDIV` writes, from the general registers alone. -/
def value (unsigned : Bool) (x : Forms.Divide.Operands) (g : Vector (BitVec 64) 31) : BitVec 64 :=
  if x.wide then div unsigned (rd64G x.Rn g) (rd64G x.Rm g)
  else (div unsigned (rd32G x.Rn g) (rd32G x.Rm g)).setWidth 64

theorem div_zero (unsigned : Bool) {w : Nat} (a : BitVec w) : div unsigned a 0#w = 0#w := by
  cases unsigned <;> simp [div]

theorem div_intMin {w : Nat} : div false (BitVec.intMin w) (-1#w) = BitVec.intMin w := by
  simp only [div, Bool.false_eq_true, ↓reduceIte]
  exact BitVec.intMin_sdiv_neg_one

private theorem floor_nat (n d : Nat) (hd : 0 < d) : ((n : Rat) * (d : Rat)⁻¹).floor = ((n / d : Nat) : Int) := by
  have pos : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
  have cancel (q : Rat) : q * (d : Rat) * (d : Rat)⁻¹ = q := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt pos), Rat.mul_one]
  have ipos : (0 : Rat) < (d : Rat)⁻¹ := Rat.inv_pos.mpr pos
  apply Int.le_antisymm
  · apply Int.lt_add_one_iff.mp
    apply Rat.floor_lt_iff.mpr
    rw [← cancel (((n / d : Nat) : Int) + 1 : Int)]
    apply (Rat.mul_lt_mul_right ipos).mpr
    have := Nat.lt_mul_div_succ n hd
    rw [Nat.mul_comm] at this
    exact_mod_cast this
  · apply Rat.le_floor_iff.mpr
    rw [← cancel (((n / d : Nat) : Int) : Rat)]
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt ipos)
    exact_mod_cast Nat.div_mul_le_self n d

private theorem inv_neg (q : Rat) : (-q)⁻¹ = -q⁻¹ := by
  by_cases zero : q = 0
  · subst q; decide +kernel
  have nonzero : -q ≠ 0 := fun h => zero (by rw [← Rat.neg_neg q, h]; rfl)
  have one : -q * -q⁻¹ = 1 := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, Rat.mul_inv_cancel q zero]
  calc (-q)⁻¹ = (-q)⁻¹ * (-q * -q⁻¹) := by rw [one, Rat.mul_one]
    _ = -q⁻¹ := by rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ nonzero, Rat.one_mul]

/-- The model's division of two integers: an exact rational number, rounded towards zero. The model's own names for
these steps are outside the vocabulary of the card, so they are written out. -/
private def roundedQuotient (n d : Int) : Int :=
  if decide ((n : Rat) * (d : Rat)⁻¹ < ((0 : Int) : Rat)) = true
    then -(-((n : Rat) * (d : Rat)⁻¹)).floor else ((n : Rat) * (d : Rat)⁻¹).floor

/-- It is the division towards zero. -/
private theorem round_tdiv (n d : Int) (hd : d ≠ 0) : roundedQuotient n d = n.tdiv d := by
  unfold roundedQuotient
  have key (a b : Nat) (hb : 0 < b) : 0 ≤ (a : Rat) * (b : Rat)⁻¹ :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hb)))
  have plus (a b : Nat) (hb : 0 < b) :
      (if decide ((a : Rat) * (b : Rat)⁻¹ < ((0 : Int) : Rat)) = true
        then -(-((a : Rat) * (b : Rat)⁻¹)).floor else ((a : Rat) * (b : Rat)⁻¹).floor) = ((a / b : Nat) : Int) := by
    rw [ite_eq_right (by simpa using Rat.not_lt.mpr (key a b hb)), floor_nat a b hb]
  have minus (a b : Nat) (hb : 0 < b) :
      (if decide (-((a : Rat) * (b : Rat)⁻¹) < ((0 : Int) : Rat)) = true
        then -(-(-((a : Rat) * (b : Rat)⁻¹))).floor else (-((a : Rat) * (b : Rat)⁻¹)).floor) =
      -((a / b : Nat) : Int) := by
    by_cases h : -((a : Rat) * (b : Rat)⁻¹) < ((0 : Int) : Rat)
    · rw [ite_eq_left (by simpa using h), Rat.neg_neg, floor_nat a b hb]
    · have zero : (a : Rat) * (b : Rat)⁻¹ = 0 := by
        apply Rat.le_antisymm _ (key a b hb)
        apply Rat.not_lt.mp
        intro positive
        exact h (by simpa using Rat.neg_lt_neg positive)
      have quotient := floor_nat a b hb
      rw [zero] at quotient
      rw [ite_eq_right (by simpa using h), zero, ← quotient]
      decide +kernel
  obtain ⟨a, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> obtain ⟨b, rfl | rfl⟩ := Int.eq_nat_or_neg d
  all_goals have hb : 0 < b := by omega
  · rw [Rat.intCast_natCast, Rat.intCast_natCast, plus a b hb, ← Int.ofNat_tdiv]
  · rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.intCast_natCast, inv_neg, Rat.mul_neg, minus a b hb,
      Int.tdiv_neg, ← Int.ofNat_tdiv]
  · rw [Rat.intCast_neg, Rat.intCast_natCast, Rat.intCast_natCast, Rat.neg_mul, minus a b hb,
      Int.neg_tdiv, ← Int.ofNat_tdiv]
  · rw [Rat.intCast_neg, Rat.intCast_neg, Rat.intCast_natCast, Rat.intCast_natCast, inv_neg, Rat.neg_mul,
      Rat.mul_neg, Rat.neg_neg, plus a b hb, Int.neg_tdiv_neg, ← Int.ofNat_tdiv]

/-- The quotient of the Arm model, written out for the same reason. -/
private def exactQuotient (unsigned : Bool) {w : Nat} (a b : BitVec w) : Int :=
  if IsZero b then 0
  else roundedQuotient (Forms.Multiply.signedOrUnsigned unsigned a) (Forms.Multiply.signedOrUnsigned unsigned b)

private theorem ofInt_div (unsigned : Bool) {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (exactQuotient unsigned a b) = div unsigned a b := by
  unfold exactQuotient
  by_cases zero : b = 0#w
  · subst b
    have isZero : IsZero (0#w) = true := by simp [IsZero, Sail.BitVec.castWidth, Sail.BitVec.length]
    rw [ite_eq_left isZero, div_zero]
    simp
  have nonzero : ¬ IsZero b = true := by
    simpa [IsZero, Sail.BitVec.castWidth, Sail.BitVec.length] using zero
  rw [ite_eq_right nonzero]
  cases unsigned
  · have hd : b.toInt ≠ 0 := fun h => zero (BitVec.eq_of_toInt_eq (by simpa using h))
    have r := round_tdiv a.toInt b.toInt hd
    simp only [Forms.Multiply.signedOrUnsigned, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (BitVec.ofInt w) r).trans ?_
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_ofInt]
    exact (BitVec.toInt_sdiv a b).symm
  · have hd : (b.toNat : Int) ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq (by simpa using h))
    have r := round_tdiv (a.toNat : Int) (b.toNat : Int) hd
    simp only [Forms.Multiply.signedOrUnsigned, ↓reduceIte]
    refine (congrArg (BitVec.ofInt w) r).trans ?_
    rw [← Int.ofNat_tdiv, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, div, ite_eq_left rfl, BitVec.toNat_udiv]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)

/-- The value of the Arm model is `value`, for every input. -/
theorem result_eq (unsigned : Bool) (x : Forms.Divide.Operands) (r : Regs) :
    Forms.Divide.result Rat unsigned x r = value unsigned x r.gpr := by
  change (if x.wide = true then
      ArmFull.Functions.integer_subrange (exactQuotient unsigned (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn r)
        (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rm r)) 63 0
    else BitVec.setWidth 64
      (ArmFull.Functions.integer_subrange (exactQuotient unsigned (IsaWitness.Forms.Impl.Forms.AddSubShift.rd32 x.Rn r)
        (IsaWitness.Forms.Impl.Forms.AddSubShift.rd32 x.Rm r)) 31 0)) = _
  unfold value
  by_cases wide : x.wide = true
  · rw [ite_eq_left wide]
    exact (ite_eq_left wide).trans ((IsaWitness.Release.Export.Walk.Slice.low64 _).trans (ofInt_div unsigned _ _))
  · rw [ite_eq_right wide]
    exact (ite_eq_right wide).trans
      (congrArg (BitVec.setWidth 64) ((IsaWitness.Release.Export.Walk.Slice.low32 _).trans (ofInt_div unsigned _ _)))

/-- The program shape of a form whose value uses the model's real numbers. -/
private theorem realCases_shape {F : Type} (E : RealBtiStep.ExecSpec F) (see : Int) (x : F)
    (sites : List Nat) (Wr : Regs → Regs) (fp : Footprint) (he : E.prog Rat x = regProg sites Wr fp) :
    ∀ c ∈ RealBtiStep.cases E see [], RegShape see [] sites Wr fp (c.prog Rat x) := by
  have base := btiCases_shape (E.forCarrier Rat) see [] x sites Wr fp he Rat
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact base (BtiStep.caseOff (E.forCarrier Rat) see []) List.mem_cons_self
  rcases List.mem_cons.1 hc with rfl | hc
  · exact base (BtiStep.caseOn (E.forCarrier Rat) see []) (List.mem_cons_of_mem _ List.mem_cons_self)
  · cases hc

private theorem divide {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (unsigned : Bool) (opsFn : D.Fields → Forms.Divide.Operands)
    (hcases : D.cases = RealBtiStep.cases (Forms.Divide.execSpec unsigned opsFn) f.seeIndex [])
    (x : D.Fields) (cf : classifyForm w = some f) (enc : D.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w (opsFn x).Rd.toNat (value unsigned (opsFn x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) := by
  refine regForm r g f D hdata cf f.seeIndex [] Forms.Divide.sites
    (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 (opsFn x).Rd
      (Forms.Divide.result Rat unsigned (opsFn x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint (opsFn x).Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) (opsFn x).Rd.toNat
    (fun u => value unsigned (opsFn x) (gprVec u))
    (hWg_of_gpr (fun reg => IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 (opsFn x).Rd
      (Forms.Divide.result Rat unsigned (opsFn x) reg) reg) _ (value unsigned (opsFn x)) (fun reg => by rw [result_eq, writeX64_gprA]))
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  rw [hcases]
  exact realCases_shape _ _ x _ _ _ rfl

theorem udiv {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Divide.Udiv.Fields)
    (cf : classifyForm w = some Forms.Divide.Udiv.form) (enc : Forms.Divide.Udiv.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (value true (Forms.Divide.Udiv.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  divide r g _ Forms.Divide.Udiv.data rfl true Forms.Divide.Udiv.operands rfl x cf enc

theorem sdiv {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : Forms.Divide.Sdiv.Fields)
    (cf : classifyForm w = some Forms.Divide.Sdiv.form) (enc : Forms.Divide.Sdiv.data.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (value false (Forms.Divide.Sdiv.operands x) (gprVec (projRegs s)))
        (userNZCV (projRegs s)) :=
  divide r g _ Forms.Divide.Sdiv.data rfl false Forms.Divide.Sdiv.operands rfl x cf enc

end CertiFFI.Card.Walk.Divide

namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem stepUdivTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Divide.Udiv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Divide.Udiv.form)
    (enc : Divide.Udiv.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (CertiFFI.Card.Walk.Divide.value true (Divide.Udiv.operands x) g))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := CertiFFI.Card.Walk.Divide.udiv cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepUdiv {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Divide.Udiv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Divide.Udiv.form)
    (enc : Divide.Udiv.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (CertiFFI.Card.Walk.Divide.value true (Divide.Udiv.operands x) g))
        sp fl V) :=
  Timed.forget (stepUdivTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepSdivTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Divide.Sdiv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Divide.Sdiv.form)
    (enc : Divide.Sdiv.data.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (CertiFFI.Card.Walk.Divide.value false (Divide.Sdiv.operands x) g))
        sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := CertiFFI.Card.Walk.Divide.sdiv cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

theorem stepSdiv {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : Divide.Sdiv.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Divide.Sdiv.form)
    (enc : Divide.Sdiv.data.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (CertiFFI.Card.Walk.Divide.value false (Divide.Sdiv.operands x) g))
        sp fl V) :=
  Timed.forget (stepSdivTimed good det x mem nextMem hw nr hnext cf enc)

end CertiFFI.Card.Walk.OpStep
end
