/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Cycle.Interface.CallContractV2
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.UserView.Interface.Abi

open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Std.Cycle.Call.CallContractW

set_option autoImplicit false
namespace CertiFFI.Card.Rules.Release.Export.CallLift
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi

@[expose] public section

/-- `w` is `v` with its EL0 byte read replaced: every other call-view field agrees. -/
def SameButMem (v w : CallViewW) : Prop := w = { v with mem := w.mem }

section
variable {A B σ : Type} (stepA : A → A → Prop) (stepB : B → B → Prop)
  (projA : A → CallViewW) (projB : B → CallViewW)
  (contA : A → VA → Option (BitVec 8)) (contB : B → VA → Option (BitVec 8))
  (KW : VA → Prop) (Resv : CallViewW → Nat → Prop) (TA : A → Prop) (TB : B → Prop)
  (entry : VA) (C : CallContractW σ) (α : B → A)

/-- The lift's hypotheses on the abstraction (safety part). -/
structure LiftSafe : Prop where
  hproj : ∀ b, SameButMem (projA (α b)) (projB b)
  hcont : ∀ b va, ¬ KW va → contB b va = contA (α b) va
  hterm : ∀ b, TA (α b) → TB b
  hentry : ∀ s ret g, CallEntryW projB Resv entry C s ret g →
    CallEntryW projA Resv entry C (α s) ret g
  hwrites : ∀ s g va, C.writes (projA (α s)) g va → C.writes (projB s) g va
  hpost : ∀ s t g g', C.post (projA (α s)) g (projA (α t)) g' → C.post (projB s) g (projB t) g'
  hstep : ∀ s ret g, CallEntryW projB Resv entry C s ret g → ∀ u,
    ReachedBeforeW stepB projB TB s ret u ∨ u = s → ∀ u', stepB u u' →
      stepA (α u) (α u') ∨ α u' = α u ∨ TB u'

end
end
end CertiFFI.Card.Rules.Release.Export.CallLift
