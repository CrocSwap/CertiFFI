/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrame
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameV1

@[expose] public section
namespace CertiFFI.Card.RegisterFrame
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- A shifted-register logical write (shift 0) keeps the user registers. -/
theorem logical_hWu (op : LogicalOp) (iv : Bool)
    (o : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands)
    (h1 : o.sf = 1#1) (h2 : o.shift = 0#2) (h3 : o.imm6 = 0#6) (r : Regs) :
    UserKept r (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op iv false o r) := by
  rw [V.logical_wr op iv o h1 h2 h3]; exact userKept_writeX64 _ _ _

/-- A shifted-register add/subtract write (no flags) keeps the user registers. -/
theorem addSub_hWu (op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (h1 : x.sf = 1#1) (r : Regs) :
    UserKept r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r) := by
  rw [V.addSub_wr op x h1]; exact userKept_writeX64 _ _ _

/-- A shifted-register logical write (shift 0) keeps `UserKeptV1`. -/
theorem logical_hWu1 (op : LogicalOp) (iv : Bool)
    (o : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands)
    (h1 : o.sf = 1#1) (h2 : o.shift = 0#2) (h3 : o.imm6 = 0#6) (r : Regs) :
    UserKeptV1 r (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op iv false o r) :=
  ⟨logical_hWu op iv o h1 h2 h3 r,
    by rw [V.logical_wr op iv o h1 h2 h3]; exact extraKept_writeX64 _ _ _⟩

/-- A shifted-register add/subtract write (no flags) keeps `UserKeptV1`. -/
theorem addSub_hWu1 (op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (h1 : x.sf = 1#1) (r : Regs) :
    UserKeptV1 r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r) :=
  ⟨addSub_hWu op x h1 r, by rw [V.addSub_wr op x h1]; exact extraKept_writeX64 _ _ _⟩

end CertiFFI.Card.RegisterFrame
