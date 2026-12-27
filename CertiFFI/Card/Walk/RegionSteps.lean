/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Region

/-! Generic single-step lifters and SESE diamond combinators for `Region.Contract` and
`Region.RelContract` (D2872 / D2874 / D2883).

Automatically discharges `Cursor.advance` low-half and code-disjointness side conditions from
`Env.Safe`, so each instruction template (register op, load, store, branch, call) and each
SESE RC diamond (`IncDiamond` / `DecDiamond`) is a small, uniform wrapper. -/

open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
open CertiFFI.Card.Walk.Site (el0ReadByte_seeReset)
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem Env.Safe.half {E : Env} (good : E.Safe) {p : BitVec 64} {w : BitVec 32} (h : E.code p w) :
    p.getLsbD 55 = false :=
  (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by have e := good.low p w h; omega)).low

theorem Env.Safe.codeByteLow {E : Env} (good : E.Safe) {p : BitVec 64} {w : BitVec 32}
    (h : E.code p w) {i : Nat} (hi : i < 4) :
    (p + BitVec.ofNat 64 i).getLsbD 55 = false := by
  refine (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_).low
  have e := good.low p w h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- Advance a `Region.At` and produce a 1-step `Region.Run` from any single-cycle post-state
whose writes stay within `TagClosed E.writes`. -/
theorem stepAdvance {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (hp : t.regs._PC = nextPC)
    (agree : Agree rebuildLocs (seeReset s).regs (seeReset t).regs)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (frame : OwnWritesView s t (TagClosed E.writes)) :
    Run E 1 s t ∧ At E nextPC t := by
  have half : nextPC.getLsbD 55 = pc.getLsbD 55 := by
    rw [good.half nextMem, good.half mem]
  have codeFrame : ∀ q b, E.code q b → ∀ i < 4,
      el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? (seeReset s) (q + BitVec.ofNat 64 i) := by
    intro q b hb i hi
    have hlow := good.codeByteLow hb hi
    have hclr := good.clear q b hb i hi
    have eq := frame (q + BitVec.ofNat 64 i) hlow hclr
    rw [el0ReadByte_seeReset]
    exact eq
  obtain ⟨cur', walk⟩ := cur.advance hw cyc hp half nextMem codeFrame
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  exact ⟨Run.ofStep good mem atPC cur cyc walk agree extra vec frame
    (fun _ => (next_btype_s3 B hw.av hw.ne cyc).trans cur.ready.next), hp, nextW, nextMem, cur'⟩

/-- Convenience `OwnWritesView` builder for any read-only / register-only instruction. -/
theorem ownWrites_of_noWrite {W : BitVec 64 → Prop} {s t : State}
    (h : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    OwnWritesView s t W := by
  intro q hlo _
  change el0ReadByte? t q = el0ReadByte? s q
  rw [h q hlo, el0ReadByte_seeReset]

/-- Convenience `OwnWritesView` builder for any bounded write instruction (`WritePost`). -/
theorem ownWrites_of_foot {E : Env} {s t : State} {va : BitVec 64} {n : Nat}
    (h : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (inW : ∀ q, InFoot va n q → TagClosed E.writes q) :
    OwnWritesView s t (TagClosed E.writes) := by
  intro q hlo hnot
  change el0ReadByte? t q = el0ReadByte? s q
  rw [h q hlo (fun hinf => hnot (inW q hinf)), el0ReadByte_seeReset]

/-- Lift a single-instruction transition into a `Region.Contract`. -/
theorem Contract.ofSingle {E : Env} {pc nextPC : BitVec 64} {P Q : State → Prop}
    (step : ∀ s, At E pc s → P s → ∃ t, Run E 1 s t ∧ At E nextPC t ∧ Q t) :
    Contract E pc nextPC P Q := by
  intro s hAt hP
  obtain ⟨t, r, hAt', hQ⟩ := step s hAt hP
  exact ⟨1, t, r, hAt', hQ⟩

/-- Two-way SESE diamond: entry branch at `pc₀` dispatches to `pcT` (when `cond s`) or `pcF`
(when `¬ cond s`), and both arms merge at `pcM` establishing `Q`. -/
theorem Contract.diamond2 {E : Env} {pc₀ pcT pcF pcM : BitVec 64}
    {P PT PF Q : State → Prop} (cond : State → Prop)
    (stepT : Contract E pc₀ pcT (fun s => P s ∧ cond s) PT)
    (stepF : Contract E pc₀ pcF (fun s => P s ∧ ¬ cond s) PF)
    (armT : Contract E pcT pcM PT Q)
    (armF : Contract E pcF pcM PF Q) :
    Contract E pc₀ pcM P Q :=
  Contract.branch cond (stepT.seq armT) (stepF.seq armF)

/-- Three-way SESE diamond (exact shape of Lean RC `IncDiamond` and `DecDiamond`):
hot branch at `pc₀` dispatches to `pcFast` (when `isFast s`) or `pcCold` (when `¬ isFast s`);
cold branch at `pcCold` dispatches to `pcM` (no-op when `isNoop s`) or `pcCall` (runtime call
when `¬ isNoop s`), merging back to `pcM`. -/
theorem Contract.diamond3 {E : Env} {pc₀ pcFast pcCold pcCall pcM : BitVec 64}
    {P PFast PCold PCall Q : State → Prop}
    (isFast : State → Prop) (isNoop : State → Prop)
    (hotFast : Contract E pc₀ pcFast (fun s => P s ∧ isFast s) PFast)
    (fastArm : Contract E pcFast pcM PFast Q)
    (hotCold : Contract E pc₀ pcCold (fun s => P s ∧ ¬ isFast s) PCold)
    (coldNoop : Contract E pcCold pcM (fun s => PCold s ∧ isNoop s) Q)
    (coldTake : Contract E pcCold pcCall (fun s => PCold s ∧ ¬ isNoop s) PCall)
    (coldCallArm : Contract E pcCall pcM PCall Q) :
    Contract E pc₀ pcM P Q :=
  Contract.diamond2 isFast hotFast hotCold fastArm
    (Contract.branch isNoop coldNoop (coldTake.seq coldCallArm))

/-- D2874 relational twin of `diamond2`: under a public-determined branch condition, both runs
take the same arm of the SESE diamond. -/
theorem RelContract.diamond2 {E : Env} {pc₀ pcT pcF pcM : BitVec 64}
    {P PT PF Q : State → Prop} {Rel RelT RelF Rel' : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂, Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (cond : State → Prop)
    (pubCond : ∀ s₁ s₂, P s₁ → P s₂ → Rel s₁ s₂ → (cond s₁ ↔ cond s₂))
    (stepT : RelContract E pc₀ pcT (fun s => P s ∧ cond s) PT Rel RelT Obs)
    (stepF : RelContract E pc₀ pcF (fun s => P s ∧ ¬ cond s) PF Rel RelF Obs)
    (armT : RelContract E pcT pcM PT Q RelT Rel' Obs)
    (armF : RelContract E pcF pcM PF Q RelF Rel' Obs) :
    RelContract E pc₀ pcM P Q Rel Rel' Obs :=
  RelContract.branch cond pubCond (stepT.seq obsTrans armT) (stepF.seq obsTrans armF)

/-- D2874 relational twin of `diamond3`: under public-determined `isFast` and `isNoop`
(e.g. Lean object header `m_rc`), both runs take the identical arm of a 3-way RC diamond. -/
theorem RelContract.diamond3 {E : Env} {pc₀ pcFast pcCold pcCall pcM : BitVec 64}
    {P PFast PCold PCall Q : State → Prop}
    {Rel RelFast RelCold RelCall Rel' : State → State → Prop}
    {Obs : State → State → State → State → Prop}
    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂, Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)
    (isFast : State → Prop) (isNoop : State → Prop)
    (pubFast : ∀ s₁ s₂, P s₁ → P s₂ → Rel s₁ s₂ → (isFast s₁ ↔ isFast s₂))
    (pubNoop : ∀ s₁ s₂, PCold s₁ → PCold s₂ → RelCold s₁ s₂ → (isNoop s₁ ↔ isNoop s₂))
    (hotFast : RelContract E pc₀ pcFast (fun s => P s ∧ isFast s) PFast Rel RelFast Obs)
    (fastArm : RelContract E pcFast pcM PFast Q RelFast Rel' Obs)
    (hotCold : RelContract E pc₀ pcCold (fun s => P s ∧ ¬ isFast s) PCold Rel RelCold Obs)
    (coldNoop : RelContract E pcCold pcM (fun s => PCold s ∧ isNoop s) Q RelCold Rel' Obs)
    (coldTake : RelContract E pcCold pcCall (fun s => PCold s ∧ ¬ isNoop s) PCall RelCold RelCall Obs)
    (coldCallArm : RelContract E pcCall pcM PCall Q RelCall Rel' Obs) :
    RelContract E pc₀ pcM P Q Rel Rel' Obs :=
  RelContract.diamond2 obsTrans isFast pubFast hotFast hotCold fastArm
    (RelContract.branch isNoop pubNoop coldNoop (coldTake.seq obsTrans coldCallArm))

end CertiFFI.Card.Walk.Region
end
