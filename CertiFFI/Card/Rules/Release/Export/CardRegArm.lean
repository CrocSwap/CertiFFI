/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CardCycle
public import CertiFFI.Card.Rules.Release.Export.SvebRegForm
public import IsaWitness.Release.Export.SvebReachFrame
/-!
# IsaWitness.Release.Export.CardRegArm

D2, register-form arm: a word whose form has the register shape (`RegShape`, as in the card kit's
`regForm_case_run`) meets `FormRunOkAt`. Both execution routes are covered. In the direct route, the
classified form's case runs normally, and its register write keeps `PSTATE.EL`. The SEE-retry
route cannot happen, because the first classified form's case runs normally and never raises.
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.CardCycle
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.CardRegArm
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.SvebM1b

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **D2 register-form arm.** -/
theorem regArm [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hWel : ∀ r, (Wr r).PSTATE.EL = r.PSTATE.EL)
    (hbti : ∀ sF sX drawn, ReachExec u sF sX drawn w →
      ∀ s' : State, s'.regs = Register.SEE.set see sX.regs → btiFault s' = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv u c0 acc) :
    FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs reach hform
  obtain ⟨hc, _, hroute⟩ := hform
  rcases hroute with ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, _, hrun0, _⟩
  · obtain ⟨t, hrun, hregs, _⟩ := SvebM1b.regForm_case_run I hI hcanon f D hdata w hcf see ks
      sites Wr fp x hx hprog d hcl cs hc sExec (hbti sF sExec drawn reach)
    refine ⟨t, hrun, ?_⟩
    rw [hregs, hWel]
    show (Register.SEE.get sExec.regs, sExec.regs.PSTATE).2.EL = 0#2
    rw [(IsaWitness.Release.Export.SvebM1b.reach_regs hS4 H reach).2.2]
    exact H.ready.el0
  · obtain ⟨t, hrun, _⟩ := SvebM1b.regForm_case_run I hI hcanon f D hdata w hcf see ks
      sites Wr fp x hx hprog d0 hcl0 c0 hc0 sX (hbti sF sX drawn reach)
    rw [hrun] at hrun0
    cases hrun0

end CertiFFI.Card.Rules.Release.Export.CardRegArm
end
