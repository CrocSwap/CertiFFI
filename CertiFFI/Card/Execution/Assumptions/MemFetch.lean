/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section

namespace CertiFFI.Card.Execution.Assumptions
open IsaWitness.Std.Leak
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- [F] Lane L3 (`M8 + M5 + M7`) contract. -/
class UserMemFetchFacts (canon : InventoryWitnesses) : Prop where
  fetchWord_of_reachExec : ∀ {inv : InventoryWitnesses} {s sF sX : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32},
    S3HypG canon inv s c acc → ReachExec s sF sX drawn w →
    ∃ alt ∈ (Translate.translate c (memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
      ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        w = readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa
  flatMapFrame_desc : ∀ {s t : State},
    t.mem = s.mem → (∀ va, cfgAt t va = cfgAt s va) → DescDisjoint s → DescDisjoint t
  flatMapFrame_inj : ∀ {s t : State} {P : BitVec 64 → Prop},
    t.mem = s.mem → (∀ va, cfgAt t va = cfgAt s va) → El0PAInjOn s P → El0PAInjOn t P

end CertiFFI.Card.Execution.Assumptions
