/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Forms.Export.Inventory

@[expose] public section
open IsaWitness.ModelIface.Model
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.Std.BtiStep
set_option autoImplicit false
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- The register program: draw counters, then one `setRegs` of `W`. -/
def regProg (sites : List Nat) (W : Regs → Regs) (fp : Footprint) : Prog :=
  bumps sites (.setRegs (fun _ => W) fp .done)

/-- The program shape of a register form at fields `fl`: the decode prefix, the optional
branch-target check, then `regProg sites Wr fp`. -/
def RegShape (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint) (p : Prog) :
    Prop :=
  ∃ bti : Bool, p = decodePrefix see ks (if bti then .test btiFault
    (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => regProg sites Wr fp)
    (regProg sites Wr fp) else regProg sites Wr fp)

/-- The program shape of a BTI-split form's case at fields `x`, for any program `P0`: the decode
prefix, the optional branch-target check, then `P0`. -/
def BtiShape (see : Int) (ks : List Nat) (P0 : Prog) (p : Prog) : Prop :=
  ∃ bti : Bool, p = decodePrefix see ks (if bti then .test btiFault
    (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => P0) P0 else P0)

end CertiFFI.Card.Rules.Release.Export.SvebM1b
