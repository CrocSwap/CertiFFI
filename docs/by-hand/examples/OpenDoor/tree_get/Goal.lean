import OpenDoor.tree_get.Paths
import CertiFFI.Card.Entry.CallSafety.TreeMemory
noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
namespace OpenDoor.tree_get
open Steps.tree_get Linked
abbrev block : Block := ⟨.reg 3,32,8,
  [⟨0,8,1,[]⟩,⟨8,8,1,[]⟩,⟨16,8,1,[]⟩,⟨24,8,1,[]⟩],.read,false,false⟩
abbrev fork : Fork := ⟨⟨block,0,0⟩,8⟩
abbrev Item := Contents block.parts
abbrev T := Tree fork
abbrev key (x : Item) : Ptr := x.2.2.1[0]
def child (query k : Ptr) (l r : T) := if k ≤ query then r else l

/-- On inequality the loop follows one link. A null child takes the exit. -/
def Round : Prop :=
  ∀ {plan : AccessPlan} {E : Env}, Loaded image plan E → E.Safe → CodeDet E.code →
  ∀ (s : State) (P : Ptr → Prop) (t : StateSnap) (a : Ptr) (x : Item) (l r : T),
  TreeAt t.V fork t.g[3] (.branch a x l r) → Access.ReadGrant s a 32 →
  (∀ b, Claim.bytes a 32 b → P b) → key x ≠ t.g[1] →
  let next := child t.g[1] (key x) l r
  RecordedContractN plan E P 6 (site image 7) (site image (if next.root = 0 then 11 else 7))
    (atSnap s t) (fun u => ∃ z, atSnap s z u ∧ z.sp = t.sp ∧ z.V = t.V ∧
      (∀ i (hi : i < 31), i ≠ 3 → i ≠ 4 → z.g[i] = t.g[i]) ∧
      TreeAt z.V fork z.g[3] next)
end OpenDoor.tree_get
end
