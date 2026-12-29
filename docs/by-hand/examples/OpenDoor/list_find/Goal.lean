import OpenDoor.list_find
import CertiFFI.Card.Entry.CallSafety.Works
noncomputable section
namespace OpenDoor.list_find
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std
abbrev links : Chain := ⟨.reg 0, 0, 0⟩
abbrev cell : Block := ⟨.reg 0, 24, 8,
  [⟨0,8,1,[]⟩,⟨8,8,1,[]⟩,⟨16,4,1,[]⟩,⟨20,4,1,[]⟩], .read, false, false⟩
abbrev Item := Contents cell.parts
abbrev key (x : Item) : BitVec 64 := x.2.1[0]
-- The first index whose key equals x1. The list length signals absence.
def index (s : State) (ns : List Item) := ns.findIdx fun x => key x == s.regs.gpr[1]
def position (s : State) (ns : List Item) : Option Nat :=
  if index s ns < ns.length then some (index s ns) else none
-- Five instructions per mismatch. A hit takes five more, a miss three more.
def cost (s : State) (ns : List Item) : Nat :=
  if index s ns < ns.length then 5 * index s ns + 5 else 5 * ns.length + 3
def Goal : Prop :=
  Chained code [] [] links cell [] false 3 .void (some 0) []
    (fun s _ ns => cost s ns) (fun s _ ns => ⟨(), position s ns, (), []⟩)
end OpenDoor.list_find
end
