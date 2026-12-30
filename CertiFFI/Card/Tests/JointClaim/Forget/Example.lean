/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Forget.Witness

/-! A concrete middle match supplies both the nonempty handed witness and the example for the conditional certificate. -/
noncomputable section
namespace CertiFFI.Card.Tests.Forget
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.Listed
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Walk CertiFFI.Card.Entry.CallSafety.Versions
open Fields
set_option autoImplicit false
set_option maxRecDepth 16000
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Tests.Forget CertiFFI.Card.Tests.Forget.Steps.forget
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)

namespace Example

theorem nodeAreasEq : listAreas s0 H.lists held.lists = nodeAreas := by
  change ([⟨true,ptr s0 0,24⟩,⟨true,ptr s0 1,24⟩,⟨true,ptr s0 2,24⟩] : List Area) = _
  rw [firstPtr,middlePtr,lastPtr]

theorem full : Ordinary H.blocks H.arrays s0 held.blocks held.arrays ∧
    LongStructs H.structs held.structs ∧ LongLists H.lists held.lists ∧
    ∀ A ∈ H.structAreas s0 held ++ listAreas s0 H.lists held.lists, 2^32 ≤ A.start.toNat := by
  refine ⟨⟨?_,?_,trivial⟩,trivial,⟨show 2 ≤ 3 by decide,trivial⟩,?_⟩
  · show ∀ A ∈ [(⟨true,ends.base s0,16⟩ : Area)], 2^32 ≤ A.start.toNat
    rw [x0]; decide
  · show 16 + 0 < 2^32
    decide
  · change ∀ A ∈ [] ++ listAreas s0 H.lists held.lists, 2^32 ≤ A.start.toNat
    rw [nodeAreasEq]; decide

theorem elsewhere :
    ∀ A ∈ allAreas, ∀ i < 4, ¬ Claim.bytes A.start A.size (target + BitVec.ofNat 64 i) := by
  rintro A ma i hi ⟨j,hj,e⟩
  have d := congrArg BitVec.toNat e
  simp only [allAreas,nodeAreas,List.mem_cons,List.not_mem_nil,or_false] at ma
  rcases ma with rfl|rfl|rfl|rfl|rfl <;>
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at d hj <;> omega

abbrev entries : List HandedBy := [.node found]
theorem witness : Joint.Example H .fixed true none none ((), ())
    (fun x m => allowed x m ∧ ∀ e ∈ entries, e.handed H x m ≠ [])
    (fun _ _ => 4624) 4624 value handed := by
  refine ⟨0,Steps.forget.accessPlan,machine,s0,own,(),held,⟨rfl,by decide⟩,
    Steps.forget.loaded codeHere,safe,Platform.Linked.det checked,here,by decide,by decide +kernel,
    ⟨[],_,fun _ => rfl,resultCall,trivial⟩,nofun,nofun,nofun,⟨nofun,trivial⟩,nofun,?_,
    given,⟨ok,?_⟩,stack.aligned,fun _ => stack,rfl,?_,nofun,nofun,?_,?_,?_,?_,?_,nofun,?_⟩
  · intro f mf _
    cases List.mem_singleton.mp mf
    refine ⟨⟨_,freeHere⟩,show target ≠ home by decide,?_⟩
    change ∀ A ∈ H.allAreas 0 s0 () 4624 held ++ [], ∀ i < 4, ¬ Claim.bytes A.start A.size (target + BitVec.ofNat 64 i)
    rw [areas,List.append_nil]
    exact elsewhere
  · intro e he
    cases List.mem_singleton.mp he
    change hs s0 held ≠ []
    rw [hit]; nofun
  · change ApartAll [] (H.allAreas 0 s0 () 4624 held ++ [])
    rw [areas,List.append_nil]
    exact Platform.Linked.apart_known (by decide)
  · change ApartAll (oneRoot [ends] []) ((⟨true,0x100000070#64,4624⟩ : Area) ::
      ⟨true,ends.base s0,16⟩ :: (listAreas s0 H.lists held.lists).map (fun a => {a with written := true}))
    rw [x0,nodeAreasEq]
    exact Platform.Linked.apart_known (by decide)
  · intro _
    refine ⟨nofun,?_⟩
    change own.Starts (hs s0 held)
    rw [hit]; exact begins
  · intro _
    refine ⟨?_,fun i hi => ⟨i,hi,rfl⟩⟩
    change AwayOr own 4624 s0 (hs s0 held) (H.allAreas 0 s0 () 4624 held)
    rw [areas,hit]
    exact separate
  · intro _
    refine ⟨?_,onlyThese⟩
    change HeapGiven own machine (hs s0 held)
    rw [hit]; exact heap
  · intro _
    refine ⟨?_,full⟩
    change ∀ A ∈ [(⟨true,ends.base s0,16⟩ : Area)], 0 < A.size
    simp
  · unfold Header.Distinct
    decide

theorem shows : ExampleShows H .fixed ((), ()) allowed (fun _ _ => 4624) 4624 value handed (.node found) :=
  Joint.Example.shows (l := entries) (allowed := allowed) witness _ (List.mem_cons_self ..)

theorem returns : Joint.Example H .fixed true none none ((), ()) allowed (fun _ _ => 4624) 4624 value handed :=
  Joint.Example.weaken (fun _ _ h => h.1) witness

end Example

theorem result :
    CertifiedJoint H (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowed
      (fun _ _ => 4624) 4624 none (fun _ => value) handed :=
  Fields.rest ⟨(),Example.returns⟩ works

theorem Example.runs :
    CertifiedJoint H (Choice := Unit) .fixed .back (fun _ => ((), ())) [] [] allowed
      (fun _ _ => 4624) 4624 none (fun _ => value) handed := result
#print axioms CertiFFI.Card.Tests.Forget.result
#print axioms CertiFFI.Card.Tests.Forget.Example.shows
