/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Export.InstructionFacts.Theorems
public import CertiFFI.Card.Rules.Std.MemModel.Interface.Seqlock
public section
/-!
# Lane CO stage C3 consumer: seqlock reader snapshot (cat level, any carrier)

`seqlock_read_snapshot`: in a well-formed execution, let a reader pass load the sequence
counter (`rs1`), a datum (`rd`) and the counter again (`rs2`), ordered by `DMB LD`, full `DMB` or
acquire (`Seqlock.ReadPass`), with both counter loads reading the same write `ws`. Let `WO` be
the writer's order, acyclic together with `Cat.ob` (this already implies the `external` axiom,
so `Cat.Consistent` is not needed). Then the datum load

1. reads no write `co`-older than a data write the writer ordered before `ws` (no stale data:
   the reader sees at least the snapshot published by `ws`);
2. reads no data write the writer ordered after a `co`-later counter write `ws'` (no torn data:
   nothing from the next write section).

Scope (burn-5 r1 M3): the conclusions are per data load and do not use the counter's parity.
When `ws` is odd (the writer is mid-update), (2) does not exclude data writes `WO`-after `ws`
itself; a consumer adds "the value of `ws` is even, so `ws` closes an update". With `WO := ∅`
both conclusions are vacuous: the strength is in the consumer's `WO`. On runs `WO` is the step
order of the kernel's atomic steps, and `ReadPass.ord1/ord2` need barrier events in the run
carrier, which the bridge does not produce yet (named open piece O-RunBarriers,
`docs/memmodel/CONCURRENCY-C1-C3.md`).

Proof: each violation closes a cycle in `Cat.ob ∪ WO` through `rfe`/`fre` (`obs`) and the reader's
`bob` edges.
-/

namespace CertiFFI.Card.Rules.Std.MemModel.Seqlock
open IsaWitness.Std.MemModel
set_option autoImplicit false

variable {E : Type} {v : Variant} {ex : CandidateExec E}

private theorem m_of_r'' {a : E} (h : ex.R a) : ex.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inl h

private theorem m_of_w'' {a : E} (h : ex.W a) : ex.M a := by
  simp only [CandidateExec.M, CandidateExec.setOf, Event.isM, Bool.or_eq_true]
  exact Or.inr h

private theorem ob_of_bob' {a b : E} (h : Cat.bob ex a b) : Cat.ob v ex a b :=
  Theorems.ob_of_hwReqs
    (Or.inl (TransGen.single (Or.inl (TransGen.single (Or.inr (Or.inr (Or.inr h)))))))

/-- Reader ordering is in `Cat.ob`. -/
theorem ob_of_readOrdered {a b : E} (ha : ex.Exp a ∧ ex.R a) (hna : ¬ ex.NoRet a)
    (hb : ex.Exp b ∧ ex.M b) (h : ReadOrderedBefore ex a b) : Cat.ob v ex a b := by
  apply ob_of_bob'
  rcases h with ⟨d, h1, hd, h2⟩ | ⟨d, h1, hd, h2⟩ | ⟨hAQ, hpo⟩
  · exact Or.inl (Or.inr (Or.inl
      ⟨b, ⟨d, ⟨d, ⟨a, ⟨rfl, Or.inl ⟨ha, hna⟩⟩, h1⟩, ⟨rfl, hd⟩⟩, h2⟩, ⟨rfl, Or.inl hb⟩⟩))
  · exact Or.inl (Or.inl (Or.inl
      ⟨b, ⟨d, ⟨d, ⟨a, ⟨rfl, Or.inl ⟨ha.1, m_of_r'' ha.2⟩⟩, h1⟩, ⟨rfl, hd⟩⟩, h2⟩,
        ⟨rfl, Or.inl hb⟩⟩))
  · have hAQ' : ((ex.Exp a ∧ ex.R a) ∧ ex.A a) ∨ ((ex.Exp a ∧ ex.R a) ∧ ex.Q a) := by
      rcases hAQ with hA | hQ
      · exact Or.inl ⟨ha, hA⟩
      · exact Or.inr ⟨ha, hQ⟩
    exact Or.inr (Or.inr (Or.inl ⟨b, ⟨a, ⟨rfl, hAQ'⟩, hpo⟩, ⟨rfl, Or.inl hb⟩⟩))

private theorem ob_of_rfe' {a b : E} (ha : ex.Exp a ∧ ex.M a) (hb : ex.Exp b ∧ ex.M b)
    (h : ex.rf a b) (hext : ex.extRel a b) : Cat.ob v ex a b :=
  Theorems.ob_of_obs (Or.inl ⟨b, Or.inl ⟨b, ⟨a, ⟨rfl, ha⟩, ⟨h, hext⟩⟩, ⟨rfl, hb⟩⟩, Or.inr rfl⟩)

private theorem ob_of_fre' {a b : E} (ha : ex.Exp a ∧ ex.M a) (hb : ex.Exp b ∧ ex.M b)
    (h : ex.fr a b) (hext : ex.extRel a b) : Cat.ob v ex a b :=
  Theorems.ob_of_obs
    (Or.inl ⟨b, Or.inr ⟨b, ⟨a, ⟨rfl, ha⟩, ⟨.inl h, hext⟩⟩, ⟨rfl, hb⟩⟩, Or.inr rfl⟩)

/-- **C3.4 seqlock reader snapshot** (see module doc). -/
theorem seqlock_read_snapshot (hwf : ex.WellFormed v) (WO : Rel E)
    (hacyc : Irreflexive (rPlus (rUnion (Cat.ob v ex) WO)))
    {rs1 rd rs2 ws : E} (hp : ReadPass ex rs1 rd rs2)
    (hw : ex.Exp ws ∧ ex.W ws) (hrf1 : ex.rf ws rs1) (hrf2 : ex.rf ws rs2) :
    (∀ wd0 w', ex.Exp wd0 → WO wd0 ws → ex.rf w' rd → ¬ ex.co w' wd0) ∧
    (∀ ws' wd', ex.Exp ws' → ex.Exp wd' → ex.co ws ws' → WO ws' wd' → ¬ ex.rf wd' rd) := by
  have hE1 : ex.Exp rs1 ∧ ex.M rs1 := ⟨hp.rs1_exp.1, m_of_r'' hp.rs1_exp.2⟩
  have hEd : ex.Exp rd ∧ ex.M rd := ⟨hp.rd_exp.1, m_of_r'' hp.rd_exp.2⟩
  have hE2 : ex.Exp rs2 ∧ ex.M rs2 := ⟨hp.rs2_exp.1, m_of_r'' hp.rs2_exp.2⟩
  have hEw : ex.Exp ws ∧ ex.M ws := ⟨hw.1, m_of_w'' hw.2⟩
  have hob_1d : Cat.ob v ex rs1 rd := ob_of_readOrdered hp.rs1_exp hp.rs1_ret hEd hp.ord1
  have hob_d2 : Cat.ob v ex rd rs2 := ob_of_readOrdered hp.rd_exp hp.rd_ret hE2 hp.ord2
  have hob_w1 : Cat.ob v ex ws rs1 := ob_of_rfe' hEw hE1 hrf1 (hp.ext1.1 ws hrf1)
  have lift : ∀ {a b : E}, Cat.ob v ex a b → rPlus (rUnion (Cat.ob v ex) WO) a b :=
    fun h => .single (.inl h)
  have trans : ∀ {a b c : E}, rPlus (rUnion (Cat.ob v ex) WO) a b →
      rPlus (rUnion (Cat.ob v ex) WO) b c → rPlus (rUnion (Cat.ob v ex) WO) a c :=
    fun h1 h2 => TransGen.trans h1 h2
  refine ⟨?_, ?_⟩
  · intro wd0 w' hE0 hwo hrf hco
    have hW0 : ex.W wd0 := (hwf.co_loc _ _ hco).2.1
    have hfr : ex.fr rd wd0 := ⟨w', hrf, hco⟩
    have hob_d0 : Cat.ob v ex rd wd0 :=
      ob_of_fre' hEd ⟨hE0, m_of_w'' hW0⟩ hfr (hp.extd.2 wd0 hfr)
    exact hacyc wd0 (trans (.single (.inr hwo))
      (trans (lift hob_w1) (trans (lift hob_1d) (lift hob_d0))))
  · intro ws' wd' hEs' hEd' hco hwo hrf
    have hWs' : ex.W ws' := (hwf.co_loc _ _ hco).2.1
    have hWd' : ex.W wd' := (hwf.rf_type _ _ hrf).1
    have hob_dd : Cat.ob v ex wd' rd :=
      ob_of_rfe' ⟨hEd', m_of_w'' hWd'⟩ hEd hrf (hp.extd.1 wd' hrf)
    have hfr : ex.fr rs2 ws' := ⟨ws, hrf2, hco⟩
    have hob_2s : Cat.ob v ex rs2 ws' :=
      ob_of_fre' hE2 ⟨hEs', m_of_w'' hWs'⟩ hfr (hp.ext2.2 ws' hfr)
    exact hacyc ws' (trans (.single (.inr hwo))
      (trans (lift hob_dd) (trans (lift hob_d2) (lift hob_2s))))

end CertiFFI.Card.Rules.Std.MemModel.Seqlock
