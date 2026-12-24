/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.MappedWitness
public meta import Lean.Elab.Tactic

/-! Tactics that leave a comparison of registers to the kernel. -/

public section
namespace CertiFFI.Card.Interrupt.RegisterCheck
open Sail ArmFull Lean Elab Tactic Meta

/-- Equality of two register files, register by register, each by reflexivity in the kernel, except
the one bank entry and the one field whose equations are given. -/
elab "regs_rfl" entry:ident proof:term:max field:ident other:term:max : tactic => do
  let g ← getMainGoal
  let some (ty, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  let special ← realizeGlobalConstNoOverload entry
  let given ← elabTerm proof none
  let fieldPf ← elabTerm other none
  let env ← getEnv
  let fields := getStructureFields env ``Regs
  let ctor := mkConst ``Regs.mk
  let mut fn := ctor
  let mut pf ← mkEqRefl ctor
  for i in [0:fields.size] do
    let x := Expr.proj ``Regs i a
    let y := Expr.proj ``Regs i b
    let t ← whnfR (← inferType x)
    let t ← if t.isForall then pure t else whnf t
    let p ← if t.isForall then
        withLocalDeclD `k t.bindingDomain! fun k => do
          let .const n _ := t.bindingDomain! | throwError "bank index"
          let info ← getConstInfoInduct n
          let xk := mkApp x k
          let motive ← mkLambdaFVars #[k] (← mkEq xk (mkApp y k))
          let minors ← info.ctors.toArray.mapM fun c =>
            if c == special then pure given else mkEqRefl (mkApp x (mkConst c))
          let body := mkAppN (mkConst (n ++ `casesOn) [Level.zero]) (#[motive, k] ++ minors)
          mkFunExt (← mkLambdaFVars #[k] body)
      else if fields[i]! == field.getId then pure fieldPf else mkEqRefl x
    pf ← mkCongr pf p
    fn := mkApp fn x
  g.assign (← mkExpectedTypeHint pf (← mkEq a b))
  let _ := ty

/-- Reflexivity, checked by the kernel only. -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← whnfR (← instantiateMVars (← g.getType))).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)
end CertiFFI.Card.Interrupt.RegisterCheck

