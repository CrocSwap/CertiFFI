/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Cards

@[expose] public noncomputable section
/-! The D2775 comparator uses the equivalent direct form from D2767.
The statements retain the architecture proof as an explicit open input. -/
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard IsaWitness.Std.UserView
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- Each uninterrupted step preserves every low-half user byte, including tagged views. -/
def unchanged (xs : List RunStep) : Prop :=
  ∀ left st right, xs = left ++ st :: right →
    ∀ v : VA, v.getLsbD 55 = false → userMem st.pre v = userMem st.post v

/-- Exception entry compares the pre-state with the actual intermediate state. -/
def noDelta (xs : List RunStep) (os : List Source) : Prop :=
  ∀ (i : Nat) st o, xs[i]? = some st → os[i]? = some o → ∀ v, ¬ delta st o v

theorem unchanged_iff (xs : List RunStep) :
    unchanged xs ↔ boundedWrites (fun _ _ => False) xs := by
  constructor
  · intro same left st right eq v low diff
    exact (diff (same left st right eq v low)).elim
  · intro writes left st right eq v low
    apply Classical.byContradiction
    intro diff
    obtain ⟨_,bad,_⟩ := writes left st right eq v low diff
    exact bad

theorem noDelta_iff (xs : List RunStep) (os : List Source) :
    noDelta xs os ↔ attempts (fun _ _ => False) xs os := by
  constructor
  · intro same i st o hs ho v change
    exact (same i st o hs ho v change).elim
  · intro writes i st o hs ho v change
    obtain ⟨_,bad,_⟩ := writes i st o hs ho v change
    exact bad

def StorelessReturns (r : LaunchRecord) (M : RealSys) (k : LinuxK) (s : State)
    (N : Nat) (ret : VA) (post : LinuxK → State → Prop) : Prop :=
  ∃ ps refK refO z, PathOf (user r.main) k s ps refK refO k z ∧
    ps.length ≤ N ∧ CardReturned ret z ∧ (∀ p ∈ ps, ¬ CardReturned ret p.pre) ∧
    post k z ∧ unchanged ps ∧
    ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
      CardReturned ret t → (∀ a ∈ xs, ¬ CardReturned ret a.pre) →
      Observed xs ls ∧ Matches (SignerFootprint r) k ps xs ks (ls.map Prod.snd) ∧
        Same (SignerFootprint r) k z l t ∧ post l t ∧ noDelta xs (ls.map Prod.snd)

theorem storelessReturns_iff (r : LaunchRecord) (M : RealSys) (k : LinuxK) (s : State)
    (N : Nat) (ret : VA) (post : LinuxK → State → Prop) :
    StorelessReturns r M k s N ret post ↔ Returns r M k s N ret (fun _ _ => False) post := by
  simp only [StorelessReturns, Returns, unchanged_iff, noDelta_iff]

/-- The bounded model run preserves each low-half user byte at every step. -/
def StorelessProgress (main N : Nat) (ret : VA) (post : State → Prop)
    (k : LinuxK) (s : State) : Prop :=
  ∃ xs ks os t, PathOf (user main) k s xs ks os k t ∧ xs.length ≤ N ∧
    CardReturned ret t ∧ (∀ st ∈ xs, ¬ CardReturned ret st.pre) ∧ post t ∧ unchanged xs

theorem storelessProgress_iff (main N : Nat) (ret : VA) (post : State → Prop)
    (k : LinuxK) (s : State) :
    StorelessProgress main N ret post k s ↔ progress main N ret (fun _ _ => False) post k s := by
  simp only [StorelessProgress, progress, unchanged_iff]

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
