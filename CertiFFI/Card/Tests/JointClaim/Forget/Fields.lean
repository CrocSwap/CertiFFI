/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Statement
import CertiFFI.Card.Tests.JointClaim.Forget.Code
/-! Every field of forget's certificate but `works` and the example (`returns`). The two are hypotheses here. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget.Fields
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 20000
abbrev H : Header := header fun _ => CertiFFI.Card.Tests.Forget.code
theorem settled : ∀ c ∈ H.coded, c.Settled := nofun
theorem fair : Each (fun a m => a.says.Fair m ∧ a.says.Possible a.room H.library m) H.assumed ((), ()) := ⟨⟨trivial, trivial⟩, trivial⟩
theorem outside : MemoryOutside H 0 ∧ AssumedOutside H 0 ∧ PlacesInside H 0 := by
  refine ⟨⟨nofun, nofun⟩, ?_, ?_⟩
  · intro a m d e
    cases List.mem_singleton.mp m
    cases e
    intro f mf
    cases List.mem_singleton.mp mf
    decide +kernel
  · intro a m d md
    cases List.mem_singleton.mp m
    simp only [Assumption.everywhere, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at md
    rcases md with rfl | rfl
    · exact ⟨CertiFFI.Card.Tests.Forget.code, List.mem_cons_self .., 16, by decide, by decide +kernel⟩
    · exact ⟨CertiFFI.Card.Tests.Forget.code, List.mem_cons_self .., 25, by decide, by decide +kernel⟩
theorem aligned : alignedIn H.coded H.arrays (H.code 0) (H.reaches 0) = true := by decide +kernel
theorem dataAligned : ((H.data.isEmpty && H.links.isEmpty && H.vars.isEmpty && H.structs.isEmpty && H.lists.isEmpty && H.guard.isNone) || !H.arrays.any ArrayArg.anyAddress) = true := by rfl
theorem told : H.answer.untold = [] := by rfl
theorem shiftsTold : shifted (H.structs.map (·.first) ++ H.lists.map (·.node) ++ H.blocks) H.arrays = [] := by rfl
/-- The whole certificate, if the function works and there is an example. -/
theorem rest
    (returns : ∃ _ : Unit, Example H .fixed true none none ((), ()) allowed (fun _ _ => 4624) 4624 value handed)
    (works : WorksJoint H ((), ()) 0 allowed (fun _ _ => 4624) none value handed) :
    CertifiedJoint H (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowed (fun _ _ => 4624) 4624 none (fun _ => value) handed where
  sound := sound
  settled := settled
  fair _ := fair
  outside := outside
  aligned := aligned
  byArguments := rfl
  dataAligned := dataAligned
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := told
  shiftsTold := shiftsTold
  returns := returns
  leaves i := i.elim0
  pointers k a h p := by
    match k, h with
    | 0, h => cases h; cases p
    | k + 1, h => cases h
  works _ := works
end CertiFFI.Card.Tests.Forget.Fields
end
#print axioms CertiFFI.Card.Tests.Forget.Fields.rest
