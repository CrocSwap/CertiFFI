/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Transfer

/-! A heap edit need only exhibit writable data pages for changed bytes.
Table separation follows from the source's memory backing invariant. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
set_option autoImplicit false
attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch

/-- An address in the page of a successful data-write translation. -/
def WritablePage (s : State) (p : Nat) : Prop :=
  ∃ (x : BitVec 64) (c : Cfg) (a : Access), cfgAt s x = some c ∧ a.fetch = false ∧
    a.write = true ∧ ∃ alt ∈ (translate c (memOf s) a x).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧ p / 4096 = pa / 4096

variable {s t : State}

/-- Physical bytes may be overwritten, never removed. -/
structure HeapEdit (s t : State) : Prop where
  tags : t.tags = s.tags
  changed : ∀ p, t.mem.get? p ≠ s.mem.get? p → (t.mem.get? p).isSome ∧ WritablePage s p

/-- Edits to writable data leave every original page-table descriptor intact. -/
theorem HeapEdit.descriptor (e : HeapEdit s t) (ram : DataMemoryBacked s)
    {x : BitVec 64} {c : Cfg} {a : Access} {d i : Nat} (cfg : cfgAt s x = some c)
    (read : d ∈ (translate c (memOf s) a x).reads) (hi : i < 8) :
    t.mem.get? (d + i) = s.mem.get? (d + i) := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨y,k,b,ck,nf,wr,alt,ha,p,attrs,ng,gp,out,page⟩ := (e.changed _ diff).2
  obtain ⟨last,first⟩ := ram.tablesProtected y k ck b nf wr alt ha p attrs ng gp out x c cfg a d read
  unfold pageBase at last first
  omega

attribute [local instance] CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

theorem HeapEdit.translation (e : HeapEdit s t) (ram : DataMemoryBacked s)
    {x : BitVec 64} {c : Cfg} (cfg : cfgAt s x = some c) (a : Access) :
    translate c (memOf t) a x = translate c (memOf s) a x := by
  apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
    (hMF := inferInstance)
  intro d read i hi
  have byte := e.descriptor ram cfg read hi
  simp only [Std.ExtHashMap.get?_eq_getElem?] at byte
  simp only [memOf,Std.ExtHashMap.getD_eq_getD_getElem?,byte]

theorem HeapEdit.taken (e : HeapEdit s t) (ram : DataMemoryBacked s) : TakenInv s t := by
  refine ⟨e.tags, ?_, ?_, ?_⟩
  · intro p diff
    obtain ⟨x,c,a,cfg,_,wr,ok⟩ := (e.changed p diff).2
    exact .inl ⟨x,c,a,cfg,wr,ok⟩
  · intro x c a cfg d read
    have eq : readDesc (memOf t) c.ee d = readDesc (memOf s) c.ee d := by
      refine IsaWitness.ModelIface.Arch.S3Straddle.Facts.readDesc_congr (hMF := inferInstance) c.ee ?_
      intro i hi
      have byte := e.descriptor ram cfg read hi
      unfold memOf
      rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
        ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?,byte]
    rw [eq]
    exact ⟨fun _ _ _ => rfl,id,fun _ => rfl,.inr rfl⟩
  · intro p hp
    by_cases h : t.mem.get? p = s.mem.get? p
    · rw [h]; exact hp
    · exact (e.changed p h).1

end CertiFFI.Card.Entry
end
