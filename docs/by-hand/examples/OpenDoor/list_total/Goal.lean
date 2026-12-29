import OpenDoor.list_total
import CertiFFI.Card.Entry.CallSafety.Works
noncomputable section
namespace OpenDoor.list_total
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std
abbrev links : Chain := ⟨.reg 0, 0, 0⟩
abbrev cell : Block := ⟨.reg 0, 24, 8,
  [⟨0,8,1,[]⟩,⟨8,8,1,[]⟩,⟨16,4,1,[]⟩,⟨20,4,1,[]⟩], .read, false, false⟩
abbrev Item := Contents cell.parts
abbrev count (x : Item) : BitVec 32 := x.2.2.1[0]
def total (ns : List Item) : BitVec 64 :=
  ns.foldl (fun s x => s + (count x).setWidth 64) 0
def cost (n : Nat) := if n = 0 then 4 else 4*n+5
def Goal : Prop :=
  Chained code [] [] links cell [] false 3 (.bits 0 0 64) none []
    (fun _ _ ns => cost ns.length) (fun _ _ ns => ⟨total ns,none,(),[]⟩)
end OpenDoor.list_total
end
