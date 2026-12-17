/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0WAlu
public import IsaWitness.Release.Export.TwoRunCycle
public import IsaWitness.Release.Export.TwoRunRetOff
public import IsaWitness.Release.Export.KitL1Val

/-! # `LessThanBit.CT0WAluX`: the ALU/UBFM words' decode pairing (O9b) at the `ReadyCfg` label

The decode rules ask `UserReady form` at the step start. `LtbCoreM` and `SEE = -1` give all of it
but `ImplementationParametersWellFormed` and `CensusReady` (register-only, from the card state's
`UserReadyCycle`: irqwitness's `cardMid_readyExtras`). So the word's start label here is
`ltbSX k = ltbS k` plus `ReadyCfg`; the end label is `ltbES k` as before.

`o9bX_of_rule` turns a form's `aluWord_<form>` export into `O9bWordX k` (the generated
`CT0Words`); `ltbIX_*` are the label's frames under the step's `SEE` and `X[Rd]` writes and under
`choiceOcc` changes. Standard axioms only. -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Forms
namespace CertiFFI.Generic.Card.LessThanBit.CT0WAluX
set_option autoImplicit false

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The two `UserReady` fields `LtbCoreM` lacks, and the cycle's non-secure configuration
(`NonSecureCycle`, which the cycle end label needs: `CT0T6.EndCore.ns`). -/
def ReadyCfg (s : State) : Prop :=
  ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs ∧
    IsaWitness.Std.UserView.NonSecureCycle s.regs

/-- The `I` part of word `k`'s start label. -/
def ltbIX (k : Nat) (s : State) : Prop :=
  (LtbCoreM base pa pb sec r0 s ∧ (k < 33 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb)) ∧
    ReadyCfg s

/-- Word `k`'s step start label with `ReadyCfg`. -/
noncomputable def ltbSX (k : Nat) : SLab where
  lab := (ltbS base pa pb sec r0 k).lab
  sinv := fun s => ltbIX base pa pb sec r0 k s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)

/-- The decode end label of word `k`: `ltbES k` with `NonSecureCycle`. -/
noncomputable def ltbESN (k : Nat) : SLab where
  lab := (ltbES base pa pb sec r0 k).lab
  sinv := fun s => (ltbES base pa pb sec r0 k).sinv s ∧
    IsaWitness.Std.UserView.NonSecureCycle s.regs

/-- **O9b, word `k`** at `ltbSX k`. -/
def O9bWordX (real : Type) [SailReal real] (k : Nat) : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbSX base pa pb sec r0 k) (ltbSX base pa pb sec r0 k)
    (ltbESN base pa pb sec r0 k) Eq
    (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words k))

theorem o9bX_of_rule (real : Type) [SailReal real] (k : Nat) (ws : List Loc)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧ ws.all (fun w => !w.overlaps l) = true)
    (hrule : SPairM IsaWitness.Std.Leak.eraseValue (ltbSX base pa pb sec r0 k)
      (ltbSX base pa pb sec r0 k)
      ((⟨TwoRun.aluLab (ltbPub k) (fun p => ¬ sec p), ltbIX base pa pb sec r0 k⟩ : SLab).drop ws)
      Eq (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
      (__DecodeExecute (real := real) .__A64 (words k))) :
    O9bWordX base pa pb sec r0 real k := by
  refine IsaWitness.Release.Export.CT0AluCard.spairM_mono (IsaWitness.Release.Export.CT0AluCard.slab_le_refl _) (IsaWitness.Release.Export.CT0AluCard.slab_le_refl _) ?_
    (fun _ _ h => h) hrule
  intro s s' h
  refine ⟨⟨fun l hl => h.1.regs l ?_, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩,
    ⟨h.2.1.1.1, h.2.1.2.2.2⟩, ⟨h.2.2.1.1, h.2.2.2.2.2⟩⟩
  exact List.mem_filter.mpr (hsub l hl)

theorem feat_mem (k : Nat) : Loc.field .FeatureImpl ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (by decide), rfl⟩

theorem pc_mem (k : Nat) : Loc.field ._PC ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (by decide), rfl⟩

variable {base pa pb sec r0}

theorem btype_of {k : Nat} {s : State} (h : ltbIX base pa pb sec r0 k s) :
    s.regs.PSTATE.BTYPE = 0#2 :=
  h.1.1.2.2.2.2.2.2.2.2.2.2.2.1.1

theorem ready_of {k : Nat} {f : Form} (hlt : (-1 : Int) < f.seeIndex) (hfl : f.seeFloor = none)
    {s : State} (h : ltbIX base pa pb sec r0 k s)
    (hr : s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1) :
    UserReady f s := by
  have u := h.1.1.2.2.2.2.2.1
  exact ⟨u.el0, u.aarch64, u.aa64el0, hr.2 ▸ hlt, fun k hk => (by rw [hfl] at hk; cases hk),
    u.noAArch32Above, h.2.1, u.securityEncoding, h.2.2.1⟩

/-! ## Frames of the start label's `I` part -/

theorem ltbIX_occ {k : Nat} (hc : SInvOccIndep (LtbCoreM base pa pb sec r0)) :
    SInvOccIndep (ltbIX base pa pb sec r0 k) :=
  fun s f h => ⟨⟨hc s f h.1.1, h.1.2⟩, h.2⟩

theorem ltbIX_seeSet {k : Nat} {s : State} (v : Int)
    (hc : LtbCoreM base pa pb sec r0 { s with regs := Register.SEE.set v s.regs })
    (hr : ReadyCfg { s with regs := Register.SEE.set v s.regs })
    (h : ltbIX base pa pb sec r0 k s) :
    ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs } :=
  ⟨⟨hc, h.1.2⟩, hr⟩

theorem ltbIX_writeX64 {k : Nat} {s : State} (d : BitVec 5) (x : BitVec 64)
    (hd : k < 33 → d.toNat ≠ 0 ∧ d.toNat ≠ 1)
    (hc : LtbCoreM base pa pb sec r0
      { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs })
    (hr : ReadyCfg { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs })
    (h : ltbIX base pa pb sec r0 k s) :
    ltbIX base pa pb sec r0 k { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  refine ⟨⟨hc, fun hk => ?_⟩, hr⟩
  obtain ⟨h0, h1⟩ := h.1.2 hk
  obtain ⟨a, b⟩ := hd hk
  show (Impl.Forms.AddSubShift.writeX64 d x s.regs).gpr[0] = pa ∧
    (Impl.Forms.AddSubShift.writeX64 d x s.regs).gpr[1] = pb
  rw [IsaWitness.Release.Export.KitL1.writeX64_gprA]
  exact ⟨(Vector.getElem_setIfInBounds_ne (by decide) a).trans h0,
    (Vector.getElem_setIfInBounds_ne (by decide) b).trans h1⟩

end CertiFFI.Generic.Card.LessThanBit.CT0WAluX
