import OpenDoor.list_hit
import CertiFFI.Card.Entry.CallSafety.Works
noncomputable section
namespace OpenDoor.list_hit
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std
abbrev links : Chain := ⟨.reg 0, 0, 0⟩
abbrev cell : Block := ⟨.reg 0, 24, 8,
  [⟨0,8,1,[]⟩,⟨8,8,1,[]⟩,⟨16,4,1,[]⟩,⟨20,4,1,[]⟩], .update, false, false⟩
abbrev Item := Contents cell.parts
abbrev key (x : Item) : BitVec 64 := x.2.1[0]
abbrev count (x : Item) : BitVec 32 := x.2.2.1[0]
def bump (x : Item) : Item := (x.1,x.2.1,#v[count x + 1],x.2.2.2)
def index (s : State) (ns : List Item) := ns.findIdx fun x => key x == s.regs.gpr[1]
def output (i : Nat) (ns : List Item) :=
  if h : i < ns.length then ns.set i (bump ns[i]) else ns
def cost (s : State) (ns : List Item) : Nat :=
  if index s ns < ns.length then 5 * index s ns + 10
  else if ns.length = 0 then 5 else 5 * ns.length + 4
/-- Increment just the first matching 32-bit count, with wraparound. Return 1 on a hit. -/
def Goal : Prop :=
  Chained code [] [] links cell [] false 3 (.bits 0 0 32) none []
    (fun s _ ns => cost s ns)
    (fun s _ ns => ⟨if index s ns < ns.length then 1#32 else 0#32, none, (), output (index s ns) ns⟩)
end OpenDoor.list_hit
end
