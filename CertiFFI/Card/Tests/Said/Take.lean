/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.Said.Cases
noncomputable section
namespace CertiFFI.Card.Tests.Said
open CertiFFI.Card.Entry.CallSafety.Said CertiFFI.Card.Entry.CallSafety.Said.Listed CertiFFI.Card.Entry.CallSafety
open Claim.Joint (Own History)

-- One issuance, no reuse. Allocation sizes come from the ledger.
def ledger (o : Own) (handed : List (BitVec 64 × Nat)) (h : History) (c : Claim.Joint.Call) : Ledger where
  live b := b.serial = 1 ∧ o.given h (.ofFin b.start) b.size
  handed b := b.serial = 1 ∧ (BitVec.ofFin b.start,b.size) ∈ handed
  grown b := b.serial = 1 ∧ ∃ earlier ∈ h, (BitVec.ofFin b.start,b.size) ∈ earlier.dealt.new
  permitted b := b.serial = 1 ∧ BitVec.ofFin b.start ∈ c.dealt.gone

def call : Call := { snap env owner [] v with ledger := ledger owner [] [] (record v) }
def may : Slots := [.reg 0]
def allocation : Block := ⟨1,32,2⟩
theorem candidateHere : candidate {} call may allocation :=
  ⟨⟨rfl,rfl,rfl⟩,by decide,⟨⟨0,by decide⟩,rfl⟩⟩

theorem noOrigin : ¬ S4 (only call) may := by
  intro good
  have at0 := ((good call rfl).1 ⟨0,by decide⟩).2
  rcases at0 with bad | ⟨_,_,(old | new)⟩
  · exact (by decide : (32 : Nat) ≠ 0) bad
  · exact List.not_mem_nil old.2.2
  · obtain ⟨_,bad,_⟩ := new.1.2
    contradiction

theorem noSeparation (whole : Bool) :
    ¬ separationClaim true whole (only call) may ds := by
  intro good
  have mem : block b ∈ ds := List.mem_cons_self
  have sep := ((good call rfl).2 _ mem (show Mode.change ≠ .read by decide)).2.2.2
    allocation candidateHere
  apply sep 32
  · refine ⟨fun e => by contradiction,show 32 ≤ (32 : Nat) by decide,
      show 32 < (32 : Nat)+2 by decide,Or.inr ?_⟩
    exact ⟨⟨0,2,1,[]⟩,List.mem_cons_self,Nat.zero_le _,show 0 < (0:Nat)+2*1 by decide⟩
  · exact ⟨by decide,by decide⟩

theorem askedFails :
    (head d).Asked 0 owner env [] (record v) (index d) words ∧
    ¬ S4 (only call) may ∧ ¬ S5 (only call) may ds ∧ ¬ S5_whole (only call) may ds :=
  ⟨asked,noOrigin,noSeparation false,noSeparation true⟩

end CertiFFI.Card.Tests.Said
