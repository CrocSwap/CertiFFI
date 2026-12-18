/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FormInventory
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
/-!
# M1a OPEN (a): `CycleKeepsUserSplitPL` with the census call scope (Doug D1746, D1772.1)

`cycleKeepsUserSplitPT : CycleKeepsUserSplitPL fullInventory @LandScopeQ357S @scallPT userP
userPcall cfgLocs avoidLocs`, where the call-site scope is `scallPT := LandScopeQ357S ∧
CensusEncQV2` (the census call condition of `fullInstance`). Cards with FP/SIMD forms, a raw
`takeException` or a sysreg trap discharge those kinds with sve-c's `excCallOk_fp` /
`_takeException` / `_sysTrap`, which take `S → PartTakenQ`. The census gives `PartTakenQ` at
every call that is not a memory write, a system operation or a model defect
(`partTaken_of_census`), so `callOkUnder_scallPT` moves such a kind's frame to `scallPT`.

The call scope is not assumed: `runScopePT` / `retryScopePT` derive it from the card's scopes at
`LandScopeQ357S` plus the census at every case of every inventory form (`census_args`).

Cards cite `cycleKeepsUserSplitPT`: it is strictly more usable than `cycleKeepsUserSplitPL` (whose
call scope is `LandScopeQ357S` alone), and the two witnesses are the same W11 start.

`witnessPT`: non-vacuity at `scallPT`, from the W11 witness (`FormAvoidsOkPL` is antitone in the
call scope, `formAvoidsOkPL_anti`).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Std.Cycle
namespace CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
set_option autoImplicit false

/-- The call-site scope: the run scope and the census call condition. -/
def scallPT {α : Type} (u : State) (c : Call α) : Prop := LandScopeQ357S u c ∧ CensusEncQV2 u c

theorem callArgs_and {Q1 Q2 : ∀ {α : Type}, State → Call α → Prop} {p : Prog}
    {G : Regs → Prop} (h1 : p.CallArgs Q1 G) (h2 : p.CallArgs Q2 G) :
    p.CallArgs (fun u c => Q1 u c ∧ Q2 u c) G := by
  induction p generalizing G with
  | done => trivial
  | raise _ => trivial
  | setRegs _ _ _ ih => exact ih h1 h2
  | bump _ _ ih => exact ih h1 h2
  | skip _ _ ih => exact ih h1 h2
  | peek _ _ ih => exact fun v => ih v (h1 v) (h2 v)
  | choose _ _ _ ih => exact fun v => ih v (h1 v) (h2 v)
  | test _ _ _ iht ihe => exact ⟨iht h1.1 h2.1, ihe h1.2 h2.2⟩
  | call _ _ ih =>
    exact ⟨fun u hG => ⟨h1.1 u hG, h2.1 u hG⟩, fun v => ih v (h1.2 v) (h2.2 v)⟩

/-- The census call condition at every case of a `fullInventory` form (`FormValid.callArgs_ok`
of `fullInstance`). -/
theorem census_args_of {f : Form} {W : FormWitness f}
    (hW : IsaWitness.Release.Export.FormInventory.fullInventory f = some W)
    (real : Type) [SailReal real] (cs : Case W.spec.Fields) (hc : cs ∈ W.spec.cases)
    (x : W.spec.Fields) : (cs.prog real x).CallArgs @CensusEncQV2 (fun _ => True) := by
  unfold IsaWitness.Release.Export.FormInventory.fullInventory
    IsaWitness.Forms.Api.Instance.inventory at hW
  split at hW
  · rename_i d hd
    cases hW
    exact (IsaWitness.Release.Export.FormInventory.fullInstance.valid f d hd).callArgs_ok cs hc real x
  · cases hW

/-- The census at every case of an inventory form reached through `S3HypFullG`'s `invCanon`. -/
theorem census_args {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor}
    (H : S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv s c acc)
    (d : DecodedForm inv) (real : Type) [SailReal real] (cs : Case d.witness.spec.Fields)
    (hc : cs ∈ d.witness.spec.cases) :
    (cs.prog real d.fields).CallArgs @CensusEncQV2 (fun _ => True) :=
  census_args_of (H.invCanon d.form d.witness d.inInv) real cs hc d.fields

theorem runScopePT {real : Type} [SailReal real] {inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv s c acc)
    (h : S3RunScope real @LandScopeQ357S inv s) : S3RunScope real @scallPT inv s :=
  fun sF sX sExec drawn w d cs hr hf =>
    callArgs_and (h sF sX sExec drawn w d cs hr hf) (census_args H d real cs hf.1)

theorem retryScopePT {real : Type} [SailReal real] {inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv s c acc)
    (h : S3RetryScope real @LandScopeQ357S inv s) : S3RetryScope real @scallPT inv s :=
  fun sF sX drawn w d0 c0 hr hd hc hctx =>
    callArgs_and (h sF sX drawn w d0 c0 hr hd hc hctx) (census_args H d0 real c0 hc)

/-- The census gives `PartTakenQ` at an exception call. -/
theorem partTaken_of_census_exc {u : State} {e : Exc} (h : CensusEncQV2 u (Call.exc e)) :
    PartTakenQ u (Call.exc e) :=
  h.1 trivial

/-- The census gives `PartTakenQ` at every call of an exception-shaped kind
(`k.cls = .exceptionEntry`): the `hk` of `callOkUnder_scallPT`. -/
theorem hk_exc {k : CallKind} (hcls : k.cls = .exceptionEntry) :
    ∀ {α : Type} (c : Call α) (u : State), c.kind = k → CensusEncQV2 u c →
      PartTakenQ u c := by
  intro α c u hk h
  cases c with
  | exc e => exact partTaken_of_census_exc h
  | mem m =>
    subst hk
    cases m <;> simp [Call.kind, IsaWitness.Std.Mem.Call.kind, CallKind.cls] at hcls
  | sys op =>
    subst hk
    cases op <;> simp [Call.kind, CallKind.cls] at hcls
  | userSys op =>
    subst hk
    cases op <;> simp [Call.kind, CallKind.cls] at hcls
  | barrier _ | barrierExt _ | profile _ | debug _ | failDsbTransaction | pac _ | query _
  | defect _ =>
    subst hk
    simp [Call.kind, CallKind.cls] at hcls

/-- A kind's frame at `PartTakenQ` is a frame at `scallPT` when the census gives `PartTakenQ`
at that kind's calls (for an exception-shaped kind: `hk_exc rfl`). A card writes
`callOkUnder_scallPT (hk_exc rfl) (excCallOk_fp @PartTakenQ P h fun _ _ h => h)`. -/
theorem callOkUnder_scallPT {P : State → Prop} {k : CallKind} {ws : List Loc}
    (hk : ∀ {α : Type} (c : Call α) (u : State), c.kind = k → CensusEncQV2 u c →
      PartTakenQ u c)
    (h : CallOkUnder @PartTakenQ P k ws) : CallOkUnder @scallPT P k ws :=
  fun c hck s hS hP => h c hck s (hk c s hck hS.2) hP

/-- **M1a OPEN (a).** `cycleKeepsUserSplitPL` with the call-site scope `scallPT`. -/
theorem cycleKeepsUserSplitPT :
    CycleKeepsUserSplitPL IsaWitness.Release.Export.FormInventory.fullInventory @LandScopeQ357S
      @scallPT userP userPcall cfgLocs avoidLocs := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  intro real _ _ inv s c acc t w sF H hcs hWR hRS hRT hfetch hav hK hP hcyc
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  have hS0 : Agree cfgLocs (seeReset s).regs t.regs :=
    cycle_agree_splitPL cfgLocs_reach cfgLocs_end (by decide) userPcall_det hS4 H hcs hWR hRS
      (runScopePT H hRS) (retryScopePT H hRT) (userPcall_at_exec hS4 H hK hP) hfetch hav hcyc
  exact ⟨keeps_of_agree H hcs hWR hRS hK hcyc hS0,
    userP_det _ _ (agree_comp hS0 (agree_seeReset (by decide) t)) hP⟩

/-- `FormAvoidsOkPL` is antitone in the call-site scope. -/
theorem formAvoidsOkPL_anti {S S' : ∀ {α : Type}, State → Call α → Prop}
    {P : State → Prop} {inv : InventoryWitnesses} {ls : List Loc} {w : BitVec 32}
    (hS : ∀ {α : Type} (u : State) (c : Call α), S' u c → S u c)
    (h : FormAvoidsOkPL S P inv ls w) : FormAvoidsOkPL S' P inv ls w := by
  intro d hd
  obtain ⟨hw, hc⟩ := h d hd
  refine ⟨hw, fun k hk => ?_⟩
  obtain ⟨ws, hf, hws⟩ := hc k hk
  refine ⟨ws, ?_, hws⟩
  rcases hf with hf | hf
  · exact .inl hf
  · exact .inr fun c hck u hu hP => hf c hck u (hS u c hu) hP

end CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
