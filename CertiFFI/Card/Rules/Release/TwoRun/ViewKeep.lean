/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeepDefs
public import CertiFFI.Card.Rules.Release.TwoRun.LeafUpdateView

/-!
# `Release.TwoRun.ViewKeep`: the EL0 views kept by each write kind (D2122 E1)

`ViewKeep s t`: `t` has `s`'s translation configurations, its EL0 read PAs and bytes, and at
least its code images, normal leaves, fetchable PAs and read/descriptor separation. Each write
kind a card word makes besides its result gives it:
* `viewKeep_of_cfg_mem`: `cfgAt` and memory unchanged (the base case);
* `viewKeep_sameRegs`: registers and memory unchanged (draw occurrences);
* `viewKeep_seeSet`: a `SEE` write;
* `viewKeep_writeX64`: an `X[d]` write;
* `viewKeep_leafUpdate`: a translation's leaf access-flag update, under `ReadDescDisjoint`.
`ViewKeep.trans` composes them. Card notions over these views (code images, limb tables) follow by
their fields.
Not a CT0 claim.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
namespace CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

theorem ViewKeep.refl (s : State) : ViewKeep s s :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ h => h, fun _ h => h, fun _ h => h,
    fun h => h⟩

theorem ViewKeep.trans {s t u : State} (h1 : ViewKeep s t) (h2 : ViewKeep t u) : ViewKeep s u :=
  ⟨fun x => (h2.cfg x).trans (h1.cfg x), fun x => (h2.readPA x).trans (h1.readPA x),
    fun x => (h2.readByte x).trans (h1.readByte x),
    fun pc b0 b1 b2 b3 h => h2.code pc b0 b1 b2 b3 (h1.code pc b0 b1 b2 b3 h),
    fun x h => h2.leaf x (h1.leaf x h), fun x h => h2.fetch x (h1.fetch x h),
    fun h => h2.sep (h1.sep h)⟩

/-- `cfgAt` and memory unchanged. -/
theorem viewKeep_of_cfg_mem {s t : State} (hc : ∀ x, cfgAt t x = cfgAt s x) (hm : t.mem = s.mem) :
    ViewKeep s t := by
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  have hpa : ∀ x, el0ReadPA? t x = el0ReadPA? s x := fun x => by
    unfold el0ReadPA?; rw [hc x, hmo]
  refine ⟨hc, hpa, el0ReadByte?_congr hc hm, fun pc b0 b1 b2 b3 h =>
    (codeAtPC_congr hc hm pc b0 b1 b2 b3).2 h, fun x h => (normalLeaf_congr hc hm x).2 h,
    fun x h => by rw [el0FetchPA?_congr hc hm]; exact h, fun h => ?_⟩
  intro x y c pa hy hx a ha
  rw [hc y] at hy
  rw [hpa x] at hx
  rw [hmo] at ha
  exact h x y c pa hy hx a ha

/-- Registers and memory unchanged. -/
theorem viewKeep_sameRegs {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    ViewKeep s t :=
  viewKeep_of_cfg_mem (cfgAt_sameRegs hr) hm

/-- A `SEE` write. -/
theorem viewKeep_seeSet (s : State) (v : Int) :
    ViewKeep s { s with regs := Register.SEE.set v s.regs } :=
  viewKeep_of_cfg_mem (cfgAt_seeSet s v) rfl

/-- An `X[d]` write. -/
theorem viewKeep_writeX64 (s : State) (d : BitVec 5) (x : BitVec 64) :
    ViewKeep s { s with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } :=
  viewKeep_of_cfg_mem (cfgAt_writeX64' s d x) rfl

/-- A translation's leaf access-flag update, under `ReadDescDisjoint` (read PAs off the walk's
descriptors). -/
theorem viewKeep_leafUpdate [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    ViewKeep s (IsaWitness.Release.TwoRun.LeafUpdateView.upd s c alt) :=
  ⟨IsaWitness.Release.TwoRun.LeafUpdateView.cfgAt_leafUpdate s c alt,
    fun x => (IsaWitness.Release.TwoRun.LeafUpdateView.el0Read_leafUpdate hc halt sep x).1,
    fun x => (IsaWitness.Release.TwoRun.LeafUpdateView.el0Read_leafUpdate hc halt sep x).2,
    fun _ _ _ _ _ h => IsaWitness.Release.TwoRun.LeafUpdateView.codeAtPC_leafUpdate hc halt sep h,
    fun _ h => IsaWitness.Release.TwoRun.LeafUpdateView.normalLeaf_leafUpdate hc halt h,
    fun _ h => IsaWitness.Release.TwoRun.LeafUpdateView.fetchPA_leafUpdate hc halt h,
    fun _ => LeafUpdateView.readDescDisjoint_leafUpdate hc halt sep⟩

end CertiFFI.Card.Rules.Release.TwoRun.ViewKeep
