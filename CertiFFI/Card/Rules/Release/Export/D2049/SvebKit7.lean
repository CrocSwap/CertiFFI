/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Tests.State.CardW11
public import CertiFFI.Card.Tests.State.BttKeepWitness
public import CertiFFI.Card.Rules.Release.Export.SvebUserKeptProj
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebRetArm
public import CertiFFI.Card.Rules.Release.Export.SvebStepHyps
public import CertiFFI.Card.Rules.Release.Export.SvebReachFrame
public import CertiFFI.Card.Rules.Release.Export.SvebBtypeEnd
/-!
# IsaWitness.Release.Export.D2049.SvebKit7: D2049 joint witnesses (Doug D2189), batch 7

Generic rows at trivial instances (a one-instruction line, identical register files) and the
cycle rows at the concrete readable start `W11.st` (word `0x91000000`, `ADD X0, X0, #0`):
its S3 bundle (`L1CycleStartPremises357S` from `chip`, `maintained`, `code`, `run`), its
mapped fetch (`S3Fetch.Facts.s4_fetchInstr_mapped`) and its user cycle (`CardW11`).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Card.Rules.Release.Export.CardW11
open CertiFFI.Card.Rules.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.D2049.SvebKit7
open IsaWitness.Release.Export.CodeFetchView (codeWord)
set_option autoImplicit false
set_option linter.unusedVariables false
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.CodeFetchView CertiFFI.Card.Rules.Release.Export.S3RebuildStartW11
open CertiFFI.Card.Tests.State.W11
open IsaWitness.Release.Export.FormInventory (fullInventory)

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-! ## Generic rows -/

theorem w_userKept_intro : ∃ (A B : Regs), B.SP_EL0 = A.SP_EL0 ∧ B.PSTATE.EL = A.PSTATE.EL ∧
    B.PSTATE.N = A.PSTATE.N ∧ B.PSTATE.Z = A.PSTATE.Z ∧ B.PSTATE.C = A.PSTATE.C ∧
    B.PSTATE.V = A.PSTATE.V ∧
    ∀ i : Fin 32, (B._Z[i]).extractLsb' 0 128 = (A._Z[i]).extractLsb' 0 128 :=
  ⟨st.regs, st.regs, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- One straight-line step: the PC advances by 4. -/
abbrev bump (s t : State) : Prop := t.regs._PC = s.regs._PC + 4#64

/-- The two-instruction line's invariant at index `k`: the PC is `4 k` (reviewer-2 MED: a real
per-index invariant, carried by the preserve clause from index 0 to 1). -/
abbrev invB : Nat → State → Prop := fun k s => s.regs._PC = BitVec.ofNat 64 (4 * k)

/-- The line's exit: the PC is the return address `8`. -/
abbrev finB : State → Prop := fun t => t.regs._PC = 8#64

/-- The oracle: a 4-aligned PC, kept by every `bump` step. -/
abbrev qB : State → Prop := fun s => s.regs._PC.toNat % 4 = 0

theorem out08 : ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine 0#64 2 8#64 := by
  rintro ⟨k, hk, h⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> exact absurd h (by decide)

private theorem pres (k : Nat) (s t : State) (hk : k + 1 < 2)
    (hs : s.regs._PC = 0#64 + BitVec.ofNat 64 (4 * k)) (_ : invB k s) (ht : bump s t) :
    t.regs._PC = 0#64 + BitVec.ofNat 64 (4 * (k + 1)) ∧ invB (k + 1) t := by
  obtain rfl : k = 0 := by omega
  have h4 : t.regs._PC = 4#64 := by rw [ht, hs]; rfl
  exact ⟨by rw [h4]; rfl, by show t.regs._PC = _; rw [h4]⟩

private theorem last (s t : State) (hs : s.regs._PC = 0#64 + BitVec.ofNat 64 (4 * (2 - 1)))
    (_ : invB (2 - 1) s) (ht : bump s t) : t.regs._PC = 8#64 ∧ finB t := by
  have h8 : t.regs._PC = 8#64 := by rw [ht, hs]; rfl
  exact ⟨h8, h8⟩

theorem w_stepSafe_line : ∃ (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop), 4 * n < 2 ^ 64 ∧ 0 < n ∧
    ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine base n ret ∧
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) :=
  ⟨bump, 0#64, 8#64, 2, invB, finB, by decide, by decide, out08, pres, last⟩

/-- `st` with its PC moved to `0` (it already is `0`; stated by update for `rfl`). -/
abbrev s0 : State := { st with regs := { st.regs with _PC := 0#64 } }

theorem w_line_entryToReturn : ∃ (step : State → State → Prop) (base ret : BitVec 64) (n : Nat)
    (Inv : Nat → State → Prop) (Fin : State → Prop) (Q : State → Prop), 4 * n < 2 ^ 64 ∧
    0 < n ∧ ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine base n ret ∧
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) → Inv k s →
      step s t → t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Inv (k + 1) t) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) → Inv (n - 1) s →
      step s t → t.regs._PC = ret ∧ Fin t) ∧
    StepProgG step (CertiFFI.Card.Rules.Release.Export.SvebM1b.LineI base n ret Inv Fin)
      (CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine base n) Q ∧
    OracleKeptG step Q ∧ ∃ s : State, s.regs._PC = base ∧ Inv 0 s ∧ Q s :=
  ⟨bump, 0#64, 8#64, 2, invB, finB, qB, by decide, by decide, out08, pres, last,
    fun _ s _ _ _ _ => ⟨{ s with regs := { s.regs with _PC := s.regs._PC + 4#64 } }, rfl⟩,
    fun s t ht hq => by
      show t.regs._PC.toNat % 4 = 0
      rw [ht, BitVec.toNat_add]
      have h4 : (4#64).toNat = 4 := rfl
      rw [h4]
      have hq' : s.regs._PC.toNat % 4 = 0 := hq
      omega,
    s0, rfl, rfl, by show (0#64 : BitVec 64).toNat % 4 = 0; decide⟩

/-- A witness-only `SailReal` carrier on core `Rat` operations (`sqrt?` always `none`), as in
`CT0LdpCard`; no claim is stated at it. -/
@[instance_reducible] def ratReal : SailReal Rat where
  ofInt n := (n : Rat)
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := (·⁻¹)
  floor := Rat.floor
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  beq a b := decide (a = b)
  sqrt? _ := none

abbrev addE := IsaWitness.Forms.Impl.Forms.AddSubImm.execSpec false false
abbrev addW := IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false
  CertiFFI.Card.Rules.Release.Export.CardW11.addX
abbrev addF := IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false
  CertiFFI.Card.Rules.Release.Export.CardW11.addX

theorem w_kit_btiCases_shape : ∃ (F : Type) (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F)
    (see : Int) (ks : List Nat) (x : F) (sites : List Nat) (Wr : Regs → Regs) (fp : Footprint),
    E.prog x = CertiFFI.Card.Rules.Release.Export.SvebM1b.regProg sites Wr fp ∧
    ∃ (real : Type) (_ : SailReal real) (c : _),
      c ∈ IsaWitness.Forms.Impl.BtiStep.cases E see ks :=
  ⟨_, addE, 0, [], CertiFFI.Card.Rules.Release.Export.CardW11.addX, [3921, 3922, 3923], addW, addF,
    CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false _, Rat, ratReal, _, List.mem_cons_self⟩

theorem w_kit_guardedCases_shape : ∃ (F : Type) (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F)
    (reject : F → Bool) (see : Int) (ks : List Nat) (x : F), reject x = false ∧
    ∃ (sites : List Nat) (Wr : Regs → Regs) (fp : Footprint),
    E.prog x = CertiFFI.Card.Rules.Release.Export.SvebM1b.regProg sites Wr fp ∧
    ∃ (real : Type) (_ : SailReal real) (c : _),
      c ∈ IsaWitness.Forms.Impl.GuardedBtiStep.cases E reject see ks :=
  ⟨_, addE, fun _ => false, 0, [], CertiFFI.Card.Rules.Release.Export.CardW11.addX, rfl,
    [3921, 3922, 3923], addW, addF, CertiFFI.Card.Rules.Release.Export.KitL1.addSubImm_prog false false _, Rat,
    ratReal, _, List.mem_cons_self⟩

/-! ## The S3 bundle and the fetch at `W11.st` -/

theorem hyp_st : ∃ (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG fullInventory fullInventory st c acc := by
  obtain ⟨c, acc, run, good, ls⟩ := fetch
  have start : L1CycleStartPremises357S fullInventory fullInventory st c acc :=
    ⟨chip, maintained, code good ls, run⟩
  exact ⟨c, acc, CertiFFI.Card.Execution.Proof.l1CycleStart357S_toS3HypFullG start⟩

theorem w_reachFetchHyp : ∃ (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3HypFullG canon inv s c acc :=
  let ⟨c, acc, H⟩ := hyp_st
  ⟨_, _, st, c, acc, H⟩

theorem fetch_st : ∃ sF, __FetchInstr st.regs._PC st = .ok (.__A64, 0x91000000#32) sF := by
  haveI := IsaWitness.Export.S3Fetch.facts
  obtain ⟨c, acc, H⟩ := hyp_st
  have hpc : st.regs._PC = 0#64 := by decide +kernel
  have hw : codeWord 0x00#8 0x00#8 0x00#8 0x91#8 =
      0x91000000#32 := by decide
  have hIn : InScope st st.regs._PC acc c := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF st :=
    ⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, by rw [hpc]; decide,
      H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have hfw : fetchWord? st st.regs._PC = some 0x91000000#32 := by
    rw [← hw]; exact fetchWord_of_code code_st
  exact IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped st sc _ hfw

theorem w_hfw_of_fetch : ∃ (s sF0 : State) (w : BitVec 32),
    __FetchInstr s.regs._PC s = .ok (.__A64, w) sF0 ∧
    ∃ (w' : BitVec 32) (sF : State), __FetchInstr s.regs._PC s = .ok (.__A64, w') sF :=
  let ⟨sF, h⟩ := fetch_st
  ⟨st, sF, _, h, _, sF, h⟩

theorem w_ret_bti_witness : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧ IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧ s4_fetchInstr_stmt := by
  haveI := IsaWitness.Export.S3Fetch.facts
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    IsaWitness.Export.S4.s4_fetchInstr⟩

/-! ## The user cycle from `W11.st` -/

local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := IsaWitness.Release.s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

theorem w_next_btypeNext : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
    ∃ (inv : InventoryWitnesses) (s t : State), UserCycle real inv s t := by
  intro real _ _
  obtain ⟨t, h⟩ := CertiFFI.Card.Rules.Release.Export.CardW11.userCycle_w11 real
  exact ⟨_, _, t, h⟩

end CertiFFI.Card.Rules.Release.Export.D2049.SvebKit7
