/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Tables
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

open IsaWitness.Release.Export.SveV1Closed (modelFacts_ForArch)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
variable {bt : ProgramWitness.Boot}
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.L3A.Tree
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
attribute [local instance] modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

theorem total (va : BitVec 64) : (cfgAt (stateOf bt) va).isSome := by
  obtain ⟨c,h,_⟩ := half (bt := bt) va
  rw [h]; rfl

theorem lowOrFault {va : BitVec 64} {c : Cfg} (h : cfgAt (stateOf bt) va = some c) :
    Low c ∨ c.e0pd = true := by
  obtain ⟨d,hd,he⟩ := half (bt := bt) va
  rw [h] at hd
  cases hd
  exact he.imp And.right And.right

theorem dataBacked : DataMemoryBacked (stateOf bt) := by
  refine dataMemoryBacked_of_tree (stateOf bt) tabs leaves total ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro va c h
    rcases lowOrFault h with l|e
    · exact .inr (layout l)
    · exact .inl (by simp [e])
  · intro p hp
    obtain ⟨n,_,rfl⟩ := (mem_tabs _).mp hp
    simp only [tab,root]; omega
  · intro q hq
    obtain ⟨n,_,_,rfl⟩ := (mem_leaves _).mp hq
    omega
  · intro p hp i hi
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    apply backed; left; simp only [tables,tab,root]; omega
  · intro q hq i hi
    obtain ⟨n,hn,hc,rfl⟩ := (mem_leaves _).mp hq
    rw [Nat.mul_comm n] at hc ⊢
    exact backed (.inr ⟨n,hn,hc,i,hi,rfl⟩)
  · intro q hq
    obtain ⟨n,hn,_,rfl⟩ := (mem_leaves _).mp hq
    omega
  · intro p hp q hq
    obtain ⟨n,_,rfl⟩ := (mem_tabs _).mp hp
    obtain ⟨k,hk,_,rfl⟩ := (mem_leaves _).mp hq
    simp only [tab,root]; omega
  · intro k; cases bt <;> rfl

theorem reads {va : BitVec 64} {c : Cfg} (hc : cfgAt (stateOf bt) va = some c)
    (acc : Access) (a : Nat) (ha : a ∈ (translate c (memOf (stateOf bt)) acc va).reads) :
    root ≤ a ∧ a + 8 ≤ root + (1028 * 0x1000) := by
  rcases lowOrFault hc with l|e
  · obtain ⟨p,hp,lo,hi,al⟩ := tree_reads (layout l) acc va a ha
    obtain ⟨n,hn,rfl⟩ := (mem_tabs _).mp hp
    simp only [tab] at lo hi
    unfold root at *; omega
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ (by simp [e])] at ha
    cases ha

theorem readDescDisjoint : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (stateOf bt) := by
  intro x y c pa hc hp a ha i hi
  have ar := reads hc _ a ha
  obtain ⟨d,hd,_⟩ := half (bt := bt) x
  unfold el0ReadPA? at hp
  rw [hd] at hp
  change (okResult (translate d (memOf (stateOf bt)) ⟨false,true,false,true⟩ x)).bind
    (fun p => some p.1) = some pa at hp
  rcases lowOrFault hd with l|e
  · unfold okResult at hp
    split at hp
    · rename_i p' attrs ng gp upd he
      cases hp
      have hm : (⟨.ok p' attrs ng gp, upd⟩ : Alt) ∈
          (translate d (memOf (stateOf bt)) ⟨false,true,false,true⟩ x).alts :=
        by rw [he]; exact List.mem_singleton_self _
      obtain ⟨q,hq,_,h⟩ := tree_ok_page (layout l) hm rfl
      obtain ⟨n,hn,_,rfl⟩ := (mem_leaves _).mp hq
      unfold root at ar; omega
    all_goals cases hp
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ (by simp [e])] at hp
    cases hp

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
