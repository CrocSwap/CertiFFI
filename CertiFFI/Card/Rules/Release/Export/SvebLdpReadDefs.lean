/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.Cycle.Export.UserReadMapping

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
set_option autoImplicit false

/-- After a planned read from `s` to `t` with value `v`: registers unchanged, bytes and memory
from the plan; under `ReadDescDisjoint`, every low-VA EL0-visible byte is unchanged
(`readFrameOfPlan`: the walk's descriptor updates miss EL0-readable bytes). -/
def PlannedReadPost (s : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) (t : State) :
    Prop :=
  t.regs = s.regs ∧ ∃ (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    readPlan s va n = some plan ∧
    (∀ i < n, v.extractLsb' (8 * i) 8 = IsaWitness.Std.ArchExport.Mem.Store.planByte c.ee plan s.mem i) ∧
    t.mem = planUpd c.ee plan s.mem n ∧
    (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s →
      ∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x)

end CertiFFI.Card.Rules.Release.Export.SvebM1b
