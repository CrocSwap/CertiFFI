/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RegMore

open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (EndCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open CT0KernelEnv CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

open KitL1
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {f g : Nat → Bool}

/-- A multiply may use private inputs. Its only register result must stay
outside the public register set. -/
theorem multiply {form : Form} {d : FormData form}
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V) (hne : d.cases ≠ []) (lt : -1 < form.seeIndex)
    (floor : form.seeFloor = none)
    (op : d.Fields → Forms.Multiply.Operation) (args : d.Fields → Forms.Multiply.Operands)
    (casesEq : d.cases = BtiStep.cases (Forms.Multiply.execSpec op args) form.seeIndex [])
    (x : d.Fields) (mono : ∀ i, f i = true → g i = true)
    (secret : g (args x).Rd.toNat = true) : Paired (d.encode x) f g := by
  refine pairedFramed (ks := []) (sites := Forms.Multiply.drawSites (op x))
    (W := Forms.Multiply.writeResult (op x) (args x)) (fp := Forms.Multiply.footprint (args x))
    hv hne lt floor x ?_ mono (disjointWrite _ secret) false (args x).Rd rfl
  rw [casesEq]
  exact btiCases_shape _ _ _ x _ _ _ rfl Rat

open CertiFFI.Card.Walk.Listing

def checkMul (g : Nat → Bool) (op : Op) : Bool :=
  match op with
  | .madd x => g x.Rd.toNat
  | .umulh x => g x.Rd.toNat
  | _ => checkMore g op

theorem checkedMul (mono : ∀ i, f i = true → g i = true)
    (op : Op) (h : checkMul g op = true) : Paired op.encode f g := by
  unfold checkMul at h
  split at h
  · rename_i x
    exact multiply ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
      Forms.Multiply.Madd.form Forms.Multiply.Madd.data rfl) (by intro h; cases h) (by decide)
      rfl Forms.Multiply.Madd.op Forms.Multiply.Madd.operands rfl x mono h
  · rename_i x
    exact multiply ((IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
      Forms.Multiply.Umulh.form Forms.Multiply.Umulh.data rfl) (by intro h; cases h) (by decide)
      rfl Forms.Multiply.Umulh.op Forms.Multiply.Umulh.operands rfl x mono h
  · exact checkedMore mono _ h

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
end
