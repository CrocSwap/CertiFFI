/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunDitDefs
public import IsaWitness.Release.Export.KitStp
public import IsaWitness.Release.Export.KitLdpPostFacts
/-! D2502 S2. The BL immediate is relative to base+16. The scratch count
excludes the saved FP/LR pair. STP signed imm7 in doublewords permits
32 slots including that pair. No linker veneer is part of this plan. -/
@[expose] public noncomputable section
open IsaWitness.Forms.Impl
namespace CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim
set_option autoImplicit false

structure Plan where
  delta : BitVec 26
  scratch : Fin 32
  outputs : List (Fin 19)
  saved : 16 ∉ outputs

def Plan.slots (p : Plan) : List Nat := List.range (p.scratch.val + 1)

def Plan.erase (p : Plan) : List (Fin 19) :=
  (List.finRange 19).filter (fun i => i ∉ p.outputs)

def push : BitVec 32 := Forms.LoadStore.StpPre.encode ⟨1, 126, 30, 31, 29⟩
def frame : BitVec 32 := Forms.AddSubImm.Add.encode ⟨1, 29, 31, 0, 0⟩
def pop : BitVec 32 := Forms.LoadStore.LdpPost.encode ⟨1, 2, 30, 31, 29⟩
def zeroPair (i : Nat) : BitVec 32 :=
  Forms.LoadStore.StpOffset.encode ⟨1, -BitVec.ofNat 7 (2*(i+1)), 31, 31, 31⟩
def zeroX (i : Fin 19) : BitVec 32 :=
  Forms.LogicalShift.Orr.encode ⟨1, 0, 31, 0, 31, BitVec.ofNat 5 i.val⟩
def ret : BitVec 32 := Forms.Branch.RET.encode ⟨30⟩

def Plan.pre (p : Plan) : List (BitVec 32) :=
  [(IsaWitness.Release.TwoRun.Dit.Op.save 16).word, (IsaWitness.Release.TwoRun.Dit.Op.setBit 1).word, push, frame, Forms.Branch.BL.encode p.delta]

def Plan.post (p : Plan) : List (BitVec 32) :=
  [pop] ++ p.slots.map zeroPair ++ [(IsaWitness.Release.TwoRun.Dit.Op.restore 16).word] ++
    p.erase.map zeroX ++ [(IsaWitness.Release.TwoRun.Dit.Op.flags 31).word, ret]

def Plan.words (p : Plan) : List (BitVec 32) := p.pre ++ p.post

def Plan.target (p : Plan) (base : BitVec 64) : BitVec 64 :=
  base + 16#64 + (p.delta +++ 0#2).signExtend 64

end CertiFFI.Card.Rules.Release.TwoRun.Dit.Shim
