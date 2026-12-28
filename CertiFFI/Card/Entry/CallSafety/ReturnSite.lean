/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LinkFlags
public import CertiFFI.Card.Entry.RecordedCount
public import CertiFFI.Card.Entry.Site

/-! A placed call and its continuation. The caller reaches the BL before
any child fact is used. A prefix can include system instructions, while
the call itself supplies an ordinary counted record. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl.Forms
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

def CallRow (plan : AccessPlan) (E : Env) (pc target : VA) : Prop :=
  ∃ w imm d, BlSite E pc target w imm ∧ plan pc = some (.bl imm,d)

structure RetRow (plan : AccessPlan) (E : Env) (finish : VA) : Prop where
  code : E.code finish retX30Word
  placed : ∃ d, plan finish = some (.ret retX30Fields,d)

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop}
  {pc target finish : VA} {s₀ u v z dst : State} {t out : StateSnap} {k n : Nat}

theorem CallRow.ofListing {text : Listing.Text} {i d : Nat} {imm : BitVec 26}
    (good : E.Safe) (valid : text.ValidAt i) (op : text.op i = .bl imm)
    (mem : E.code pc (text.words i)) (placed : plan pc = some (text.op i,d))
    (ok : wordContinuesOk (text.words i) = true) (address : Table.destination pc imm = target)
    (fetch : ∃ w, E.code target w) : CallRow plan E pc target := by
  have cf := valid.classified
  have enc := valid.encoded
  rw [op] at cf enc placed
  change classifyForm (text.words i) = some Branch.BL.form at cf
  refine ⟨_,imm,d,⟨mem,fetch,continues_of_ok ok,cf,enc,?_,?_,address⟩,placed⟩
  · unfold IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
    rw [cf]
    decide +kernel
  · obtain ⟨w,h⟩ := fetch
    have := good.low _ _ h
    omega

theorem RetRow.ofListing {text : Listing.Text} {i d : Nat}
    (valid : text.ValidAt i) (op : text.op i = .ret retX30Fields)
    (mem : E.code finish (text.words i)) (placed : plan finish = some (text.op i,d)) :
    RetRow plan E finish := by
  have enc := valid.encoded
  rw [op] at enc placed
  rw [← enc] at mem
  exact ⟨mem,d,placed⟩

structure Prefix (E : Env) (k : Nat) (pc : VA) (s₀ : State) (t : StateSnap) (u : State) : Prop where
  run : SysRun E k s₀ u
  cursor : At E pc u
  snap : atSnap s₀ t u

def Prefix.site (p : Prefix E k pc s₀ t u) : CertiFFI.Card.Entry.Site :=
  ⟨E,s₀,u,k,pc,p.run,p.cursor⟩

theorem Prefix.start (atPC : At E pc s₀) (snap : atSnap s₀ t s₀) :
    Prefix E 0 pc s₀ t s₀ := ⟨.refl _ _,atPC,snap⟩

theorem Prefix.advance (p : Prefix E k pc s₀ t u)
    (body : RecordedContractN plan E scope n pc target (atSnap s₀ t) (atSnap s₀ out)) :
    ∃ v, Prefix E (k+n) target s₀ out v ∧ Recorded plan E scope n u v := by
  obtain ⟨v,run,atV,snap,trace⟩ := body u p.cursor p.snap
  exact ⟨v,⟨p.run.append run.toSysRun,atV,snap⟩,trace⟩

/-- A BL writes only the link register in the snapshot. -/
def link (pc : VA) (t : StateSnap) : StateSnap := { linked pc t with fl := t.fl }

@[simp] theorem link_lr (pc : VA) (t : StateSnap) : (link pc t).g[30] = pc + 4#64 := by
  simp [link,linked]

theorem link_arg (pc : VA) (t : StateSnap) (i : Fin 31) (ne : i.val ≠ 30) :
    (link pc t).g[i.val] = t.g[i.val] := by
  simp [link,linked,Ne.symm ne]

structure Entered (plan : AccessPlan) (E : Env) (scope : VA → Prop)
    (pc target : VA) (s₀ : State) (t : StateSnap) (u v : State) : Prop where
  run : Run E 1 u v
  log : Recorded plan E scope 1 u v
  cursor : At E target v
  snap : atSnap s₀ (link pc t) v
  bl : ∃ imm, Table.destination pc imm = target ∧ BlPost u v imm

theorem Entered.linkedSnap (h : Entered plan E scope pc target s₀ t u v) :
    atSnap s₀ (linked pc t) v :=
  ⟨h.snap.1,h.snap.2.1,h.snap.2.2.1,trivial,h.snap.2.2.2.2⟩

theorem Entered.prefix (h : Entered plan E scope pc target s₀ t u v)
    (p : Prefix E k pc s₀ t u) : Prefix E (k+1) target s₀ (link pc t) v :=
  ⟨p.run.append h.run.toSysRun,h.cursor,h.snap⟩

theorem enter (good : E.Safe) (det : CodeDet E.code) (row : CallRow plan E pc target)
    (p : Prefix E k pc s₀ t u) :
    ∃ v, Entered plan E scope pc target s₀ t u v := by
  obtain ⟨w,imm,d,site,placed⟩ := row
  obtain ⟨v,run,atV,bp,log⟩ := Recorded.stepBl (P := scope)
    good det site p.cursor placed site.cont.ne
  refine ⟨v,run,log,atV,⟨p.snap.1.trans run.walk,?_,bp.sp.trans p.snap.2.2.1,
    blFlags det site p.cursor bp p.snap.2.2.2.1,?_⟩,imm,site.tgt,bp⟩
  · rw [bp.gpr,p.snap.2.1,p.cursor.1]
    apply Vector.ext
    intro i hi
    simp [link,linked,Vector.setIfInBounds,Array.setIfInBounds]
    <;> rfl
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,bp.frame q]
    exact p.snap.2.2.2.2 q hq

end CertiFFI.Card.Entry.CallSafety.Return
end
