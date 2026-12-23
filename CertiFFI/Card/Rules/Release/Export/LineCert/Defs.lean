/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Core.Interface.Model
/-!
# `Release.Export.LineCert.Defs`: the per-index cycle-start bundle of ANY straight-line EL0 line

P-f (boss 08:08Z, generic run certifier). A line is `n` words `words 0 … words (n - 1)` at
consecutive PCs. Everything a card proof needs per index, with the card-specific parts as
PARAMETERS: the word at each index (`words`), the per-index site facts (`Site`, built from the
per-kind constructors below), and the per-index register predicate (`Regs`). the example’s
`Defs.StartX`/`Ready`/`Inv` are these at its own `words`, `Site` and `track = run`.
Per-kind site constructors: `siteReg` (register forms: no BTI fault at any SEE-set reach state),
`siteRet` (RET X30: no BTI fault, X30 below `2^55`), `siteBl` (BL: no BTI fault). The LDP site
stays the card's (its address depends on the LDP's fields and the limb values).
-/
@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- A register-form site: no BTI fault at any SEE-set state reached executing `w` from `u`. -/
def siteReg (w : BitVec 32) (u : State) : Prop :=
  ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false

/-- A RET X30 site: no BTI fault at the RET's SEE-set reach states, and X30 below `2^55`. -/
def siteRet (w : BitVec 32) (u : State) : Prop :=
  (∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set
      IsaWitness.Forms.Impl.Forms.Branch.RET.form.seeIndex s0.regs → btiFault s' = false) ∧
  (u.regs.gpr[30]).toNat < 2 ^ 55

/-- A BL site: no BTI fault at the BL's SEE-set reach states. -/
def siteBl (w : BitVec 32) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set
      IsaWitness.Forms.Impl.Forms.Branch.BL.form.seeIndex s0.regs → btiFault s' = false

section Line
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32)

/-- The rebuild's start facts for word `k` at `u` (the example’s `StartX` at `words`). -/
def StartX (k : Nat) (u : State) : Prop :=
  S3RetryScope real @LandScopeQ357S inv u ∧ CycleReadyKept u ∧
    CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk.userP u ∧
    (∃ sF, __FetchInstr u.regs._PC u = .ok (.__A64, words k) sF) ∧
    fetchWord? u u.regs._PC = some (words k) ∧ u.regs._PC.toNat % 4 = 0 ∧
    Register.BTypeNext.get u.regs = 0#2 ∧
    (∀ c, Translate.cfgAt u u.regs._PC = some c → c.oaBits < 56) ∧
    u.regs.PSTATE.BTYPE = 0#2

/-- The cycle-start bundle for word `k` at `u` (the example’s `Ready` at `words`, `Site`). -/
def Ready (Site : Nat → State → Prop) (k : Nat) (u : State) : Prop :=
  ∃ (c0 : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧ CfgScope u ∧
    WitnessedRetry inv u c0 acc ∧ S3RunScope real @LandScopeQ357S inv u ∧
    (∀ w' sF, __FetchInstr u.regs._PC u = .ok (.__A64, w') sF → w' = words k) ∧
    u.regs.PSTATE.EL = 0#2 ∧
    Site k u ∧ StartX (real := real) inv words k u

/-- What the step lemmas read from `Ready`: the cycle start without `StartX`, so without
`PSTATE.BTYPE = 0`. A function entered through a pointer on a page that is not guarded has this
and not `Ready`. -/
def StepReady (Site : Nat → State → Prop) (k : Nat) (u : State) : Prop :=
  ∃ (c0 : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc ∧ CfgScope u ∧
    WitnessedRetry inv u c0 acc ∧ S3RunScope real @LandScopeQ357S inv u ∧
    (∀ w' sF, __FetchInstr u.regs._PC u = .ok (.__A64, w') sF → w' = words k) ∧
    u.regs.PSTATE.EL = 0#2 ∧
    Site k u ∧ fetchWord? u u.regs._PC = some (words k)

/-- The line invariant at index `k`: the register predicate and `Ready k` at `seeReset s`. -/
def Inv (Site : Nat → State → Prop) (Regs : Nat → Vector (BitVec 64) 31 → Prop)
    (k : Nat) (s : State) : Prop :=
  Regs k s.regs.gpr ∧ Ready I hI (real := real) inv words Site k (seeReset s)

end Line
end CertiFFI.Card.Rules.Release.Export.LineCert
