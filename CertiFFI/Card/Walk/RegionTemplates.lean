/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.RegionSteps
public import CertiFFI.Card.Walk.Reg
public import CertiFFI.Card.Walk.LoadU
public import CertiFFI.Card.Walk.WriteU
public import CertiFFI.Card.Walk.BcondKept
public import CertiFFI.Card.Walk.Cbz
public import CertiFFI.Card.Walk.Direct
public import CertiFFI.Card.Walk.Bl

/-! Generic single-instruction `Region.Contract` lifters and reusable SESE templates
(`blCall`, `incDiamond`, `decDiamond`) proved once on abstract inputs (D2883, LESSONS 2026-11-19). -/

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept formAvoidsOkPL_append_left next_btype_s3)
open IsaWitness.Release.Export.Walk (BranchOk)
open IsaWitness.Release.Export.Walk.Region (ownWrites_of_noWrite)
open IsaWitness.Release.Export.KitMem (InFoot)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Region
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Lift any no-write single-cycle post-state into `Region.Run E 1 s t ∧ Region.At E nextPC t`,
automatically deriving `Agree rebuildLocs` from `next_agree` and `OwnWritesView` from `noWrite`. -/
theorem stepNoWrite {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (hp : t.regs._PC = nextPC)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (noWrite : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    Run E 1 s t ∧ At E nextPC t := by
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have av := formAvoidsOkPL_append_left hw.av
  exact stepAdvance good mem nextMem atPC cur hw cyc hp (next_agree B av cyc) extra vec
    (ownWrites_of_noWrite noWrite)

/-- Lift any bounded-footprint write post-state (`WritePost`) into `Region.Run E 1 s t ∧ Region.At E nextPC t`. -/
theorem stepWrite {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {va : BitVec 64} {n : Nat}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (hp : t.regs._PC = nextPC)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (frame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (inW : ∀ q, InFoot va n q → TagClosed E.writes q) :
    Run E 1 s t ∧ At E nextPC t := by
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have av := formAvoidsOkPL_append_left hw.av
  exact stepAdvance good mem nextMem atPC cur hw cyc hp (next_agree B av cyc) extra vec
    (ownWrites_of_foot frame inW)

/-- Generic `RegPost` step lifter (covers `mov`/`orr`, `add`, `sub`, `cmp`/`subsImm`, `movz`, `movn`). -/
theorem stepReg {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : RegPost s t w d v fl) (hp : t.regs._PC = nextPC) :
    Run E 1 s t ∧ At E nextPC t :=
  stepNoWrite good mem nextMem atPC cur hw r.cycle hp r.extra r.vec (fun q _ => r.frame q)

/-- Generic `LoadPost` step lifter (`ldr w8, [Xr]`, `ldr x20, [sp, #8]`, etc.). -/
theorem stepLoad {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {Rt : BitVec 5} {v : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : LoadPost s t Rt v) (hp : t.regs._PC = nextPC) :
    Run E 1 s t ∧ At E nextPC t :=
  stepNoWrite good mem nextMem atPC cur hw r.cycle hp r.kept.2 r.kept.1.2.2.2.2.2.2 r.frame

/-- Generic `WritePost` step lifter (`str w8, [Xr]`, `str x20, [sp, #8]`, etc.). -/
theorem stepStore {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : WritePost s t va n v) (hp : t.regs._PC = nextPC)
    (inW : ∀ q, InFoot va n q → TagClosed E.writes q) :
    Run E 1 s t ∧ At E nextPC t :=
  stepWrite good mem nextMem atPC cur hw r.cycle hp r.kept.2 r.kept.1.2.2.2.2.2.2 r.frame inW

/-- Generic `BcondKept` step lifter (`b.lt`, `b.ls`, etc.). -/
theorem stepBcond {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {x : IsaWitness.Forms.Impl.Forms.Branch.BCond.Fields}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : BcondKept s t x) (hp : t.regs._PC = nextPC) :
    Run E 1 s t ∧ At E nextPC t :=
  stepNoWrite good mem nextMem atPC cur hw r.cycle hp r.extra r.vec (fun q _ => r.frame q)

/-- Generic `CbzPost` step lifter (`cbz w8, merge`). -/
theorem stepCbz {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {x : IsaWitness.Forms.Impl.Forms.Branch.CBZ.Fields}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : CbzPost s t x) (hp : t.regs._PC = nextPC) :
    Run E 1 s t ∧ At E nextPC t :=
  stepNoWrite good mem nextMem atPC cur hw r.cycle hp r.extra r.vec (fun q _ => r.frame q)

/-- Generic `BPost` step lifter (unconditional `b merge`). -/
theorem stepJump {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} {x : BitVec 26}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : BPost s t x) (hp : t.regs._PC = nextPC) :
    Run E 1 s t ∧ At E nextPC t :=
  stepNoWrite good mem nextMem atPC cur hw r.cycle hp r.extra r.vec (fun q _ => r.frame q)

/-- Generic `BlPost` step lifter for `bl target` entering an opaque callee contract:
produces a 1-step `Region.Run` from `pc` to `target` without needing `target` in `E.code`. -/
theorem stepBl {E : Env} (good : E.Safe) {pc target : BitVec 64} {w : BitVec 32}
    {s t : State} {x : BitVec 26}
    (mem : E.code pc w) (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w) (hw : Continues w)
    (r : BlPost s t x) (hp : t.regs._PC = target) :
    Run E 1 s t ∧ t.regs._PC = target := by
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have av := formAvoidsOkPL_append_left hw.av
  obtain ⟨_, h₁, h₂⟩ := Step.cycle_hops B av r.cycle
  exact ⟨Run.ofStep good mem atPC cur r.cycle (.snoc (.snoc (.refl _) h₁) h₂)
    (next_agree B av r.cycle) r.extra r.vec (ownWrites_of_noWrite (fun q _ => r.frame q))
    (fun _ => (next_btype_s3 B hw.av hw.ne r.cycle).trans cur.ready.next), hp⟩

/-- Sequential composition of a list of `Region.Contract`s with matching endpoints.
Used by chunked generated proofs to compose `k` consecutive regions in $O(k)$ with zero
path explosion. -/
theorem Contract.chain2 {E : Env} {pc₀ pc₁ pc₂ : BitVec 64} {P₀ P₁ P₂ : State → Prop}
    (c₁ : Contract E pc₀ pc₁ P₀ P₁) (c₂ : Contract E pc₁ pc₂ P₁ P₂) :
    Contract E pc₀ pc₂ P₀ P₂ :=
  c₁.seq c₂

theorem Contract.chain4 {E : Env} {pc₀ pc₁ pc₂ pc₃ pc₄ : BitVec 64}
    {P₀ P₁ P₂ P₃ P₄ : State → Prop}
    (c₁ : Contract E pc₀ pc₁ P₀ P₁) (c₂ : Contract E pc₁ pc₂ P₁ P₂)
    (c₃ : Contract E pc₂ pc₃ P₂ P₃) (c₄ : Contract E pc₃ pc₄ P₃ P₄) :
    Contract E pc₀ pc₄ P₀ P₄ :=
  ((c₁.seq c₂).seq c₃).seq c₄

theorem Contract.chain8 {E : Env} {pc₀ pc₁ pc₂ pc₃ pc₄ pc₅ pc₆ pc₇ pc₈ : BitVec 64}
    {P₀ P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ : State → Prop}
    (c₁ : Contract E pc₀ pc₁ P₀ P₁) (c₂ : Contract E pc₁ pc₂ P₁ P₂)
    (c₃ : Contract E pc₂ pc₃ P₂ P₃) (c₄ : Contract E pc₃ pc₄ P₃ P₄)
    (c₅ : Contract E pc₄ pc₅ P₄ P₅) (c₆ : Contract E pc₅ pc₆ P₅ P₆)
    (c₇ : Contract E pc₆ pc₇ P₆ P₇) (c₈ : Contract E pc₇ pc₈ P₇ P₈) :
    Contract E pc₀ pc₈ P₀ P₈ :=
  (Contract.chain4 c₁ c₂ c₃ c₄).seq (Contract.chain4 c₅ c₆ c₇ c₈)

/-- Like `stepNoWrite`, for indirect control-flow instructions. `RET` clears `PSTATE.BTYPE`
directly (`retClear`) rather than preserving it via `Continues`; a jump through a register may
instead land on a page that is not guarded, when `E.clears` is `False`. -/
theorem stepNoWriteWithBti {E : Env} (good : E.Safe) {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s t : State} (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w)
    (av : FormAvoidsOkPL @IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall
      IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid w)
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (hp : t.regs._PC = nextPC)
    (bt : BranchOk t) (clear : E.clears → t.regs.PSTATE.BTYPE = 0#2)
    (extra : ExtraKept s.regs t.regs)
    (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (noWrite : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    Run E 1 s t ∧ At E nextPC t := by
  obtain ⟨_, _, _, B⟩ := cur.ready.start
  have half : nextPC.getLsbD 55 = pc.getLsbD 55 := by
    rw [good.half nextMem, good.half mem]
  have frame := ownWrites_of_noWrite (W := TagClosed E.writes) noWrite
  have codeFrame : ∀ q b, E.code q b → ∀ i < 4,
      el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? (seeReset s) (q + BitVec.ofNat 64 i) := by
    intro q b hb i hi
    have eq := frame (q + BitVec.ofNat 64 i) (good.codeByteLow hb hi) (good.clear q b hb i hi)
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
    exact eq
  obtain ⟨cur', walk⟩ := cur.advanceWithBti av cyc hp half bt nextMem codeFrame
  exact ⟨Run.ofStep good mem atPC cur cyc walk (next_agree B av cyc) extra vec frame clear,
    hp, nextW, nextMem, cur'⟩

end CertiFFI.Card.Walk.Region
end
