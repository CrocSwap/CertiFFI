/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Walk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Public
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs
public import CertiFFI.Card.Bridge.Release.TwoRun.CycleFetchPair
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRunUser

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- The 32 limb bytes at `p + 8` in the EL0 read view (`el0ReadByte?`, the view `CardEntryS` and
`XView` use): readable, over Normal leaves, and their PAs (the read view's translation) in `sec`. -/
def LimbPAs (p : BitVec 64) (sec : Nat → Prop) (s : State) : Prop :=
  ∀ i, i < 32 → (Translate.el0ReadByte? s (p + 8 + BitVec.ofNat 64 i)).isSome ∧
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf s (p + 8 + BitVec.ofNat 64 i) ∧
    ∀ c, Translate.cfgAt s (p + 8 + BitVec.ofNat 64 i) = some c →
    ∀ pa u, Translate.okResult (Translate.translate c (Translate.memOf s)
      { fetch := false, read := true, write := false, aligned := true }
      (p + 8 + BitVec.ofNat 64 i)) = some (pa, u) → sec pa.toNat

/-- The deployment scope before step `k`. -/
def LtbScope (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (k : Nat) (s : State) :
    Prop :=
  s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ CodeImage base s ∧ WalkBase r0 s ∧
  (k = 0 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb) ∧
  LimbPAs pa sec s ∧ LimbPAs pb sec s ∧
  Debug.Off s ∧ Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
  IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs ∧
  featureAt s.regs .FEAT_TME = false ∧ BttNotReset s.regs ∧ EdesrZero s.regs ∧
  FetchReady (fun p => ¬ sec p) s ∧ IsaWitness.Forms.TwoRun.ProfInv s.regs ∧
  featureAt s.regs .FEAT_PMUv3_ICNTR = false

/-- The label before step `k`. -/
noncomputable def ltbLab (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (k : Nat) :
    SLab where
  lab := { pub := ltbPub k, pubMem := fun p => ¬ sec p, inv := fun _ => True }
  sinv := LtbScope base pa pb sec r0 k

/-- **CT0 for the card** (statement): two runs from states public-equal at entry produce the
same observations over the card's 35 steps, entry to return, both return to the caller's `x30`,
and end public-equal. -/
noncomputable def CT0LessThanBit (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs) : Prop :=
  ∀ s s' t, SLow (ltbLab base pa pb sec r0 0) s s' →
    IsaWitness.Std.Leak.UserContentRegsEq s.regs s'.regs → RunG (UserCycle real inv) 35 s t →
    ∃ t', RunG (UserCycle real inv) 35 s' t' ∧
      SameObs IsaWitness.Std.Leak.eraseValue s t s' t' ∧
      t.regs._PC = s.regs.gpr[30] ∧ t'.regs._PC = t.regs._PC ∧
      Low (ltbLab base pa pb sec r0 35).lab t t'

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
