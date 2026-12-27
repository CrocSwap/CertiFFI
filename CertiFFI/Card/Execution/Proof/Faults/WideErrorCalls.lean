/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Defs.WideCallKinds
public import CertiFFI.Card.Execution.Proof.Effects.FaultRun
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.Class

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `WideErrorCalls` — projected `ErrorCalls` for LS64 calls (Row 248) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects

open CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Faults
namespace CertiFFI.Card.Execution.Proof.Faults
set_option autoImplicit false

/-- None of the LS64 wide memory calls are terminal under `PartTakenTerm`. -/
theorem wide_not_partTakenTerm {α : Type} (a : Call α) (hk : a.kind ∈ wideCallKinds) :
    ¬ PartTakenTerm a := by
  cases a with
  | mem op =>
    cases op <;> simp [Call.kind, Mem.Call.kind, wideCallKinds, PartTakenTerm] at hk ⊢
  | sys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | userSys op => cases op <;> simp [Call.kind, wideCallKinds] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind, wideCallKinds] at hk
  | _ => simp [Call.kind, wideCallKinds] at hk

private theorem feat_of_execInvP {W : Footprint} {r u : State} (hi : ExecInvP W r u)
    (f : Feature) : featureAt u.regs f = featureAt r.regs f := by
  have h : u.regs.FeatureImpl = r.regs.FeatureImpl := by
    have ha := hi.1.1.2 (.field .FeatureImpl) (by decide)
    exact (congrArg Regs.FeatureImpl ha).symm
  unfold featureAt
  rw [h]

/-- **D1167/D1184 `WideErrorCalls` (Row 248)**: LS64 calls in the actual form census are
incompatible with their dynamic scope (`PartTakenQ`). Feature bits agree through fetch, any SEE
retry (`ReachExec`), and earlier form steps (`ExecInvP`), so `H.ls64Out` + `H.ls64Dep` + census
membership rule out all `[.load64B, .store64B, .store64BRet]` calls without assuming
features off. -/
theorem wideErrorCalls {canon inv : InventoryWitnesses} {s sF r : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {W : Footprint} {ks : List CallKind}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    (d : DecodedForm inv) (H : S3HypFullG canon inv s c acc)
    (reach : ReachExec s sF r drawn w)
    (term : ∀ {α : Type}, Call α → Prop)
    (wide : ∀ k ∈ ks, k ∈ wideCallKinds)
    (sub : ∀ k ∈ ks, k ∈ d.witness.effects.calls) :
    IsaWitness.Release.Export.Proof.Effects.ErrorCalls @PartTakenQ W ks r @term := by
  intro α a u hk hi hq
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  have hw := wide _ hk
  have hm := cen.2.2.2.2 _ hw (sub _ hk)
  have fix := (hF.reachExec_execInv H reach).2.2.2
  have feat : ∀ f, featureAt u.regs f = featureAt s.regs f := fun f =>
    (feat_of_execInvP hi f).trans (by simp only [featureAt, fix])
  suffices ls : featureAt s.regs .FEAT_LS64 = true by
    have out := H.ls64Out ls d.form hm
    rw [d.inInv] at out
    cases out
  cases a with
  | mem op =>
    cases op with
    | load64B _ _ =>
      rw [← feat]; exact hq
    | store64B _ _ _ =>
      rw [← feat]; exact hq
    | store64BRet _ _ _ =>
      apply H.ls64Dep
      rw [← feat, ← feat .FEAT_LS64_ACCDATA]
      exact hq
    | _ => simp [Call.kind, Mem.Call.kind, wideCallKinds] at hw
  | sys op => cases op <;> simp [Call.kind, wideCallKinds] at hw
  | userSys op => cases op <;> simp [Call.kind, wideCallKinds] at hw
  | exc e => cases e <;> simp [Call.kind, Exc.kind, wideCallKinds] at hw
  | _ => simp [Call.kind, wideCallKinds] at hw

end CertiFFI.Card.Execution.Proof.Faults
