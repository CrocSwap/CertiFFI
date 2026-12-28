/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.PlacementFacts

/-! Check the common BL form and safety facts once per list of sites. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView Region
set_option autoImplicit false

def blCheck (w : BitVec 32) : Bool :=
  wordContinuesOk w && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w && decide (classifyForm w = some Branch.BL.form)

theorem placedBL {words : Nat → BitVec 32} {pcs : List Nat}
    (all : pcs.all (fun i => blCheck (words i)) = true)
    (i : Nat) (hi : i ∈ pcs) {E : Env} {pc target : BitVec 64} {imm : BitVec 26}
    (mem : E.code pc (words i)) (dst : ∃ w, E.code target w)
    (enc : Branch.BL.encode imm = words i) (low : target.toNat < 2^55)
    (addr : Table.destination pc imm = target) :
    BlSite E pc target (words i) imm := by
  have h := List.all_eq_true.mp all i hi
  simp only [blCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨mem,dst,continues_of_ok h.1.1,h.2,enc,h.1.2,low,addr⟩

/-- Certify a group of call sites sharing a destination. The immediate
comes from each instruction. Both code lookups use the supplied environment. -/
theorem placedBLs {E : Env} {pc : Nat → BitVec 64} {words : Nat → BitVec 32}
    {n : Nat} {target : BitVec 64} {sites : List Nat}
    (code : ∀ i < n, E.code (pc i) (words i)) (dst : ∃ w, E.code target w)
    (low : target.toNat < 2^55)
    (ok : sites.all (fun i =>
      let imm := (words i).extractLsb' 0 26
      decide (i < n) && blCheck (words i) && decide (Branch.BL.encode imm = words i) &&
        decide (Table.destination (pc i) imm = target)) = true) :
    ∀ i ∈ sites, ∃ w imm, BlSite E (pc i) target w imm := by
  intro i hi
  have h := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have all : [i].all (fun j => blCheck (words j)) = true := by simp [h.1.1.2]
  exact ⟨_,_,placedBL all i (by simp) (code i h.1.1.1) dst h.1.2 low h.2⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
