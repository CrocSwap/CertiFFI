/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.Launch
public import CertiFFI.Card.Rules.Release.Export.KitMemDefs
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import OSWitness.Standard.V1SealStep
public import CertiFFI.Card.Interrupt.Entry.TrustVWindow

/-! D2710. Function entry is the cut. The kernel and machine state are
quantified together. Uninterrupted progress uses only user cycles. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- Raw source-labelled interface. The atomic alternative is a slot for
a separately signed property. It is unused in uninterrupted progress. -/
abbrev Edge := LinuxK → RunStep → OSWitness.Standard.V1ProcessFrame.Source → LinuxK → Prop

def user (main : Nat) : Edge := fun k st src l =>
  src = .user ∧ st.n = main ∧ st.kind = .cycle ∧ st.env = false ∧ k = l ∧
    SailCycleV42 Rat st.pre st.post ∧ st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2

def withAtomic (main : Nat) (atomic : Edge) : Edge := fun k st src l =>
  user main k st src l ∨ (src ≠ .user ∧ st.n = main ∧ atomic k st src l)

/-- Per-cycle user-visible byte changes at every low-half address,
including tagged twins. W is parameterized by the actual preceding steps. -/
def boundedWrites (W : List RunStep → VA → Prop) (xs : List RunStep) : Prop :=
  ∀ left st right, xs = left ++ st :: right →
    ∀ v : VA, v.getLsbD 55 = false → userMem st.pre v ≠ userMem st.post v → TagClosed (W left) v

def progress (main N : Nat) (ret : VA) (W : List RunStep → VA → Prop)
    (post : State → Prop) (k : LinuxK) (s : State) : Prop :=
  ∃ xs ks os t, PathOf (user main) k s xs ks os k t ∧ xs.length ≤ N ∧
    CardReturned ret t ∧ (∀ st ∈ xs, ¬ CardReturned ret st.pre) ∧ post t ∧ boundedWrites W xs

end CertiFFI.Card.Interrupt.Entry
end
