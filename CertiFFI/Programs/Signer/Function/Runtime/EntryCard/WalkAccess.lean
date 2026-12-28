/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.BootAccess
public import CertiFFI.Card.Walk.Cursor
public import CertiFFI.Card.Interrupt.ReadFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImage
public import CertiFFI.Card.Rules.Release.Export.S3RebuildR
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence.Join
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
open CertiFFI.Card.OS.Standard (userMap_isSome)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

open CertiFFI.Card.Interrupt (rawRead Separated)
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std.Cycle.Proof.S3V2Surge
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
variable {s t : State} {c : Cfg} {a : Access} {bt : Boot} {v : VA} {p : Nat}

/-- Neither boot permits a mixed device fetch. Every successful
alternative observed by a later walk was the unique result at boot. -/
private theorem bootSuccess {b : Alt} {attrs : Attrs} {ng gp : Bool}
    (cfg : cfgAt (stateOf bt) v = some c)
    (hb : b ∈ (translate c (memOf (stateOf bt)) a v).alts)
    (ok : b.outcome = .ok p attrs ng gp) :
    (translate c (memOf (stateOf bt)) a v).alts = [b] := by
  by_cases live : Present v
  · obtain ⟨d,hd,lo,tb⟩ := lowConfig (bt := bt) live.1
    rw [cfg] at hd; cases hd
    obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp live.2
    rw [(translations (bt := bt) lo tb live.1 pc a).2.2] at hb ⊢
    split at hb
    · rename_i h
      rw [ite_eq_left h,List.mem_singleton.mp hb]
    · rw [List.mem_singleton.mp hb] at ok
      cases ok
  by_cases stop : (c.epd || c.vaOutOfRange a v || c.e0pd) = true
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ stop,List.mem_singleton] at hb
    subst b; cases ok
  obtain ⟨d,hd,hd'⟩ := half (bt := bt) v
  rw [cfg] at hd; cases hd
  rcases hd' with ⟨lo,hc⟩|⟨_,h⟩
  · have lt : untag v < 2^48 := by
      unfold untag
      cases t : c.tbid && a.fetch <;>
        simp [Cfg.vaOutOfRange,Cfg.addrTop,t,hc.tbi,hc.ia,hc.epd,hc.e0pd,lo,field,
          Nat.shiftRight_eq_div_pow] at stop <;> omega
    obtain ⟨l,hl⟩ := miss (bt := bt) hc lt live
    unfold walk at hl
    generalize he : c.walkFrom (memOf (stateOf bt)) v 4 c.startLevel c.tableBase0 {} = z at hl
    obtain ⟨rs,z⟩ := z
    change z = _ at hl
    subst z
    unfold translate at hb
    rw [ite_eq_right stop,he] at hb
    simp at hb
    subst b; cases ok
  · simp [h] at stop

private theorem cfgWalk (k : Walks s t) (v : VA) : cfgAt t v = cfgAt s v := by
  induction k with
  | refl => rfl
  | snoc _ hop ih => exact (hop.2 v).trans ih

private theorem walkBefore (k : Walks s t) (cfg : cfgAt s v = some c) (a : Access) :
    (translate c (memOf t) a v).reads = (translate c (memOf s) a v).reads ∧
    ∀ b ∈ (translate c (memOf t) a v).alts, ∀ p attrs ng gp,
      b.outcome = .ok p attrs ng gp →
      ∃ z ∈ (translate c (memOf s) a v).alts, z.outcome = .ok p attrs ng gp := by
  induction k with
  | refl => exact ⟨rfl,fun b h _ _ _ _ e => ⟨b,h,e⟩⟩
  | snoc front hop ih =>
    obtain ⟨hr,prev⟩ := takenInv_translate' hop.1 ((cfgWalk front v).trans cfg) a
    refine ⟨hr.trans ih.1,?_⟩
    intro b h p attrs ng gp e
    obtain ⟨z,hz,eq⟩ := prev b h p attrs ng gp e
    exact ih.2 z hz p attrs ng gp eq

private theorem beforeOK {u : Option LeafUpdate}
    (k : Walks (stateOf bt) t) (cfg : cfgAt (stateOf bt) v = some c)
    (ok : okResult (translate c (memOf t) a v) = some (p,u)) :
    ∃ u', okResult (translate c (memOf (stateOf bt)) a v) = some (p,u') ∧
      okAttrs (translate c (memOf t) a v) = okAttrs (translate c (memOf (stateOf bt)) a v) := by
  obtain ⟨attrs,n,g,one⟩ := IsaWitness.Release.Export.S3RebuildR.okResult_alts ok
  obtain ⟨⟨o,u'⟩,hb,e⟩ := (walkBefore k cfg a).2 ⟨.ok p attrs n g,u⟩
    (by rw [one]; exact List.mem_singleton_self _) p attrs n g rfl
  have init := bootSuccess cfg hb e
  change o = _ at e
  subst o
  refine ⟨u',?_,?_⟩
  · unfold okResult; rw [init]
  · unfold okAttrs UserTranslation.okAttrs; rw [one,init]

private def lane (s : State) (a : Access) (v : VA) :=
  (cfgAt s v).bind fun c => (okResult (translate c (memOf s) a v)).map Prod.fst

private theorem laneBefore (k : Walks (stateOf bt) t) (h : lane t a v = some p) :
    lane (stateOf bt) a v = some p := by
  obtain ⟨c,cfg,eq⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨q,u⟩,ok,e⟩ := Option.map_eq_some_iff.mp eq
  have cfg' := (cfgWalk k v).symm.trans cfg
  obtain ⟨u',old,_⟩ := beforeOK k cfg' ok
  exact Option.bind_eq_some_iff.mpr ⟨c,cfg',Option.map_eq_some_iff.mpr ⟨(q,u'),old,e⟩⟩

private theorem laneRead (s : State) (v : VA) : el0ReadPA? s v = lane s rd v := by
  unfold el0ReadPA? lane rd
  cases cfgAt s v with
  | none => rfl
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) <;> rfl

private theorem laneWrite (s : State) (v : VA) : Leak.el0WritePA? s v = lane s wrAcc v := by
  unfold Leak.el0WritePA? el0Write? lane wrAcc
  cases cfgAt s v <;> rfl

private theorem laneFetch (s : State) (v : VA) : el0FetchPA? s v = lane s fe v := by
  unfold el0FetchPA? lane fe
  cases cfgAt s v with
  | none => rfl
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases okResult (translate c (memOf s) ⟨true,false,false,true⟩ v) <;> rfl

private theorem priorView (k : Walks (stateOf bt) t) (h : EntryY.translated t v p) :
    EntryY.translated (stateOf bt) v p := by
  unfold EntryY.translated at *
  rw [laneRead,laneWrite,laneFetch] at *
  rcases h with h|h|h
  · exact .inl (laneBefore k h)
  · exact .inr (.inl (laneBefore k h))
  · exact .inr (.inr (laneBefore k h))

private theorem readForward (k : Walks s t) (cfg : cfgAt s v = some c)
    (h : (okResult (translate c (memOf s) rd v)).isSome) :
    (okResult (translate c (memOf t) rd v)).isSome := by
  induction k with
  | refl => exact h
  | snoc front hop ih =>
    exact IsaWitness.Release.Export.SvebCycleTaken.data_ok_of_taken hop.1 ((cfgWalk front v).trans cfg) ih

private theorem ramForward (k : Walks s t) (h : BackedRam s p) : BackedRam t p := by
  induction k with
  | refl => exact h
  | snoc _ hop ih => exact ⟨hop.1.2.2.2 p ih.1,ih.2⟩

private theorem disjoint (k : Walks (stateOf bt) t) (tr : EntryY.translated t v p)
    (y : VA) (d : Cfg) (cfg : cfgAt t y = some d) (a : Access)
    (z : Nat) (hz : z ∈ (translate d (memOf t) a y).reads) (i : Nat) (_ : i < 8) :
    p ≠ z + i := by
  have prev := (cfgWalk k y).symm.trans cfg
  rw [(walkBefore k prev a).1] at hz
  have := (reads prev a z hz).1
  have := belowTables (bootRead (priorView k tr))
  omega

private theorem ramAt (k : Walks (stateOf bt) t) (tr : EntryY.translated t v p) :
    BackedRam t p ∧ userMem t v = t.mem.get? p ∧
      ∃ m, userMap t v = some m ∧ m.pa = p ∧ m.attrs.device = false := by
  have old := priorView k tr
  have init := bootRead old
  have low : v.getLsbD 55 = false := by
    have lt := (readPA init).2
    unfold untag at lt
    change v.toNat.testBit 55 = false
    simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  have ram := ramForward k ((bootAccess (F := fun _ => True)).ram v p trivial old).1
  rw [laneRead] at init
  obtain ⟨c,cfg,r⟩ := Option.bind_eq_some_iff.mp init
  obtain ⟨⟨q,u⟩,ok,eq⟩ := Option.map_eq_some_iff.mp r
  change q = p at eq
  subst q
  obtain ⟨⟨b,d⟩,result⟩ := Option.isSome_iff_exists.mp (readForward k cfg (by rw [ok]; rfl))
  obtain ⟨_,prev,same⟩ := beforeOK k cfg result
  rw [ok] at prev
  obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj prev)
  have now := (cfgWalk k v).trans cfg
  have rdNow : el0ReadPA? t v = some p := by
    rw [laneRead]
    exact Option.bind_eq_some_iff.mpr ⟨c,now,Option.map_eq_some_iff.mpr ⟨(p,d),result,rfl⟩⟩
  have sep : Separated t := fun x b _ h c cfg => disjoint k (v := x) (p := b) (.inl h) x c cfg rd
  refine ⟨ram,?_,?_⟩
  · rw [rawRead sep low,rdNow]
    simp [ram.2]
  · have tr' : readTranslation t v = some (translate c (memOf t) rd v) := by
      unfold readTranslation UserTranslation.readTranslation; rw [now]; rfl
    obtain ⟨a,n,g,one⟩ := IsaWitness.Release.Export.S3RebuildR.okResult_alts ok
    have attrs : okAttrs (translate c (memOf (stateOf bt)) rd v) = some (p,a) := by
      unfold okAttrs UserTranslation.okAttrs; rw [one]
    apply mapOfReadAttrs ⟨_,tr',same.trans attrs⟩
    obtain ⟨m,hm,_,dev⟩ := ((bootAccess (F := fun _ => True)).ram v p trivial old).2.2
    have r0 : readTranslation (stateOf bt) v = some (translate c (memOf (stateOf bt)) rd v) := by
      unfold readTranslation UserTranslation.readTranslation; rw [cfg]; rfl
    unfold userMap at hm
    rw [r0] at hm
    simp [Option.filter,attrs] at hm
    subst m
    exact dev

/-- Every address still translated after descriptor updates and data
writes has a boot permission. Read the current value at that address. -/
theorem walkAccess {F : VA → Prop} (k : Walks (stateOf bt) t) :
    EntryY.AccessOK F kernel t := by
  have init := bootAccess (bt := bt) (F := F)
  have wr {v : VA} {p : Nat} (h : Leak.el0WritePA? t v = some p) :
      Leak.el0WritePA? (stateOf bt) v = some p := by
    rw [laneWrite] at h ⊢
    exact laneBefore k h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro v p hv h
    have tr : EntryY.translated t v p := .inl h
    exact ⟨(init.read _ _ hv (bootRead (priorView k tr))).1,(ramAt k tr).2.1⟩
  · intro v p hv h
    apply init.fetch v p hv
    rw [laneFetch] at h ⊢
    exact laneBefore k h
  · exact fun v p hv h => init.write v p hv (wr h)
  · intro v p _ tr
    obtain ⟨ram,rd,mp⟩ := ramAt k tr
    exact ⟨ram,logicalOfRead rd ram,mp⟩
  · exact fun v w p hv h low tr => init.aliases v w p hv (wr h) low (priorView k tr)
  · exact fun v w p q hv tag a b => init.tags v w p q hv tag (priorView k a) (priorView k b)
  · exact fun _ _ _ tr => disjoint k tr

theorem accessOfResetWalk {F : VA → Prop} (k : Walks (seeReset (stateOf bt)) (seeReset t)) :
    EntryY.AccessOK F kernel t := by
  rw [resetState] at k
  have hop : Step.Hop (seeReset t) t :=
    ⟨⟨rfl,fun _ ne => (ne rfl).elim,fun v c a h =>
        (IsaWitness.Release.Export.S3RebuildMem.takenInv_refl t).2.2.1 v c a ((Leak.AtEL.Irq.cfgAt_seeReset t v).symm.trans h),
      fun _ h => h⟩,fun v => (Leak.AtEL.Irq.cfgAt_seeReset t v).symm⟩
  exact walkAccess (.snoc k hop)

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
