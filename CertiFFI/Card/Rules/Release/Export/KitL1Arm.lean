/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardRegArm
public import CertiFFI.Card.Rules.Release.Export.KitL1Cond
import IsaWitness.Release.Export.UserSveReached
/-!
# IsaWitness.Release.Export.KitL1Arm

Cards 2 (Doug D2034), card kit lane L1: the D2 progress arms (`FormRunOkAt`) for the L1 forms.

* `regArm` (`CardRegArm`) covers every `RegShape` L1 form; its `hWel` premise for each L1 write:
  `addSubImm_hWel`, `logicalImm_hWel`, `moveWide_hWel`, `addrRel_hWel`, `addSub_hWel`,
  `logical_hWel`; its `hprog` comes from `btiCases_shape` and the form's `_prog` lemma, e.g.
  `logicalImm_cases` (`tst`, via `logicalImm_prog`) and `logical_cases` (32-bit `ORR`, via
  `logical_prog`).
* `btiArm`: any BTI-split form whose program after the decode prefix runs normally from every
  state and keeps `PSTATE.EL` (`regArm`'s argument with `btiShape_run`).
* `condSelArm`: conditional select (`CSEL`/`CSINC`/`CSINV`/`CSNEG`), `btiArm` at `condSel_run`.
-/

open IsaWitness.Release.Export.SvebM1b (BtiShape)
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.SvebM1b

/-! ## `hWel` for `regArm` -/

theorem addSubImm_hWel (S op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult S op x r).PSTATE.EL =
      r.PSTATE.EL := fun r => (addSubImm_hW S op x r).2.2

theorem logicalImm_hWel {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) :
    ∀ r : Regs,
      (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs op setFlags dst src mask r).PSTATE.EL =
        r.PSTATE.EL := fun r => (logicalImm_hW op setFlags dst src mask r).2.2

theorem moveWide_hWel (op : MoveWideOp) (x : IsaWitness.Forms.Impl.Forms.MoveWide.Fields) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.MoveWide.writeResult op x r).PSTATE.EL =
      r.PSTATE.EL := fun r => (moveWide_hW op x r).2.2

theorem addrRel_hWel (page : Bool) (o : IsaWitness.Forms.Impl.Forms.AddressRelative.Operands) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 o.Rd
      (IsaWitness.Forms.Impl.Forms.AddressRelative.value page o r) r).PSTATE.EL = r.PSTATE.EL :=
  fun r => (SvebM1b.writeX64_hW _ _ r).2.2

theorem addSub_hWel (S op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult S op x r).PSTATE.EL =
      r.PSTATE.EL := fun r => (flagWrite_hW _ _ _ _ r).2.2

theorem logical_hWel (op : LogicalOp) (inv flags : Bool)
    (x : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands) :
    ∀ r : Regs, (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op inv flags x r).PSTATE.EL =
      r.PSTATE.EL := fun r => (flagWrite_hW _ _ _ _ r).2.2

/-! ## Worked `hprog` instances (the landed `_prog` lemmas card-gen calls) -/

/-- Logical immediate (`AND`/`ORR`/`EOR`/`ANDS`; `tst` is `ANDS` with `Rd = 31`, `setFlags =
true`): every case has the register shape, via `logicalImm_prog`. -/
theorem logicalImm_cases (op : LogicalOp) (setFlags : Bool)
    (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields) (see : Int) (ks : List Nat)
    (hw : IsaWitness.Forms.Impl.Forms.LogicalImm.wrongWidth x = false)
    (hm : (IsaWitness.Forms.Impl.Forms.LogicalImm.masks x).isSome = true)
    (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases
        (IsaWitness.Forms.Impl.Forms.LogicalImm.execSpec op setFlags) see ks,
      RegShape see ks [3943]
        (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs op setFlags x.Rd x.Rn
          ((IsaWitness.Forms.Impl.Forms.LogicalImm.masks x).get hm).1)
        (IsaWitness.Forms.Impl.Forms.LogicalImm.resultFootprint setFlags x.Rd)
        (c.prog real x) :=
  btiCases_shape _ see ks x _ _ _ (logicalImm_prog op setFlags x hw hm) real

/-- Logical (shifted register; `mov wD, wzr` is 32-bit `ORR` with `Rn = Rm = 31`): every case has
the register shape, via `logical_prog`. -/
theorem logical_cases {F : Type} (op : LogicalOp) (invert flags : Bool)
    (operands : F → IsaWitness.Forms.Impl.Forms.LogicalShift.Operands) (x : F) (see : Int)
    (ks : List Nat) (hbad : IsaWitness.Forms.Impl.Forms.LogicalShift.bad (operands x) = false)
    (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases
        (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec op invert flags operands) see ks,
      RegShape see ks [3957]
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op invert flags (operands x))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint flags (operands x))
        (c.prog real x) :=
  btiCases_shape _ see ks x _ _ _ (logical_prog op invert flags operands x hbad) real

/-! ## BTI-split forms -/

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **D2 arm for a BTI-split form**: `regArm` for a `BtiShape` program `P0` that runs normally
from every state and keeps `PSTATE.EL`. -/
theorem btiArm [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (u : State) (w : BitVec 32) (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (P0 : Prog)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, BtiShape see ks P0 (c.prog real x))
    (hP0 : ∀ s' : State, ∃ t0, P0.run s' = .ok () t0 ∧ t0.regs.PSTATE.EL = s'.regs.PSTATE.EL)
    (hbti : ∀ sF sX drawn, ReachExec u sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set see sX.regs → btiFault s' = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv u c0 acc) :
    FormRunOkAt real inv u w := by
  have hrun : ∀ (d' : DecodedForm inv) (hd' : classify inv w = some d')
      (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) (s0 : State)
      (hb : ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false),
      ∃ t0, (c'.prog real d'.fields).run s0 = .ok () t0 ∧
        t0.regs.PSTATE.EL = s0.regs.PSTATE.EL := by
    intro d' hd' c' hc' s0 hb
    have hsh := case_transfer I hI (real := real) hcanon f D hdata w hcf x hx
      (BtiShape see ks P0) hprog d' hd' c' hc'
    obtain ⟨s', hr, e', -⟩ := btiShape_run see ks P0 _ hsh s0 hb
    obtain ⟨t0, h0, r0⟩ := hP0 s'
    exact ⟨t0, hr.trans h0, by rw [r0, e']; rfl⟩
  intro sF sX sExec drawn d cs reach hform
  obtain ⟨hc, _, hroute⟩ := hform
  rcases hroute with ⟨hcl, rfl⟩ | ⟨d0, c0', e, hcl0, hc0, _, hrun0, _⟩
  · obtain ⟨t, h, hel⟩ := hrun d hcl cs hc sExec (hbti sF sExec drawn reach)
    refine ⟨t, h, ?_⟩
    rw [hel, (IsaWitness.Release.Export.SvebM1b.reach_regs hS4 H reach).2.2]
    exact H.ready.el0
  · obtain ⟨t, h, _⟩ := hrun d0 hcl0 c0' hc0 sX (hbti sF sX drawn reach)
    rw [h] at hrun0
    cases hrun0

/-- **D2 arm for conditional select** (`btiArm` at `condSel_run`). -/
theorem condSelArm [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {real : Type} [SailReal real] {inv : InventoryWitnesses}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (u : State) (w : BitVec 32) (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (incr invt : Bool)
    (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, SelShape see ks incr invt o (c.prog real x))
    (hbti : ∀ sF sX drawn, ReachExec u sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set see sX.regs → btiFault s' = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv u c0 acc) :
    FormRunOkAt real inv u w :=
  btiArm I hI hcanon f D hdata u w hcf see ks
    (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o) x hx hprog
    (fun s' => by
      obtain ⟨t, h, hS, -⟩ := condSel_run incr invt o s'
      exact ⟨t, h, congrArg ProcState.EL hS.2.2.2.1⟩)
    hbti hS4 H

end CertiFFI.Card.Rules.Release.Export.KitL1
