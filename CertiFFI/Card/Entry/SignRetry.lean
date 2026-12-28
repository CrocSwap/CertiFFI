/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedCount
public import CertiFFI.Card.Walk.Pac.Function

/-! PACIASP and AUTIASP as recorded steps. PACIASP is decoded twice, and the second decoding has a target. AUTIASP is
decoded once. The proof for AUTIASP asks for the settings of `Signing`. -/
open IsaWitness.Release.Export.Walk.Pac (see_get)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Pac CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine IsaWitness.Std.TwoRun
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

/-- The word that the cycle executes is the one the cursor names. -/
theorem wordHere {s : State} {code : Text} {w w' : BitVec 32} (cur : Cursor code s s.regs._PC w)
    {sF sX : State} {drawn : ArmFull.__InstrEnc × BitVec 32} (reach : ReachExec (seeReset s) sF sX drawn w') : w' = w := by
  have r := cur.ready
  obtain ⟨cfg,acc,_,start⟩ := r.start
  have H := start.H
  have scope : InScope (seeReset s) (seeReset s).regs._PC acc cfg := by cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset s) :=
    ⟨H.ready.el0,H.ready.aarch64,H.hnoIllegal,r.aligned,H.ready.cfg.debugOff.mdscr.1,⟨acc,cfg,H.hacc,scope⟩⟩
  obtain ⟨_,_,_,_,eq,bytes⟩ := r.code
  have fw : fetchWord? (seeReset s) (seeReset s).regs._PC = some w := by
    rw [← eq]
    exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code bytes
  obtain ⟨s4,rf,fetch,_⟩ := reach
  obtain ⟨_,ok⟩ := IsaWitness.Cycle.Proof.S3V2.PartFetch.fetch_ok_of_reach H rf fw sc
  rw [ok] at fetch
  cases fetch
  rfl

theorem paciaspNoRetry {s : State} {code : Text} (cur : Cursor code s s.regs._PC Listing.Op.paciasp.encode) :
    ∀ t, ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t := by
  rintro t ⟨sF,sX,drawn,w,d,cs,e,s₁,e',tE,reach,cl,hc,_,err,see,above,_⟩
  obtain rfl := wordHere cur reach
  rw [show Listing.Op.paciasp.encode = signWord by decide +kernel] at cl above
  obtain ⟨n,z,run,hz,-⟩ := first_pass d cl cs hc sX
  rw [run] at err
  cases err
  rw [hz, see_get] at above
  exact second_pass above

theorem autiaspNoRetry {s : State} {code : Text} (cur : Cursor code s s.regs._PC Listing.Op.autiasp.encode)
    (K : Signing (seeReset s).regs) : ∀ t, ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t := by
  have e0 : Listing.Op.autiasp.encode = checkWord := by decide +kernel
  rw [e0] at cur
  rintro t ⟨sF,sX,drawn,w,d,cs,e,s₁,e',tE,reach,cl,hc,_,err,see,_⟩
  obtain rfl := wordHere cur reach
  rcases check_word cur.ready cur.bt K reach d cs cl hc with ⟨u,run,-⟩ | ⟨u,run,-⟩
  · rw [run] at err; cases err
  · rw [run] at err; cases err; cases see

namespace Recorded
variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {a b : State}

theorem single {op : Listing.Op} {pc : BitVec 64} {align : Nat} (run : Run E 1 a b) (det : CodeDet E.code) (start : At E pc a)
    (code : E.code pc op.encode) (placed : plan pc = some (op,align)) (plain : op.encode.extractLsb' 12 20 ≠ 0xD69F0#20)
    (safe : Cursor E.code a a.regs._PC op.encode → RetrySafe a op) (nd : shape op = .noData) : Recorded plan E P 1 a b := by
  apply one run.toSysRun
  intro p pre _
  obtain ⟨pos,w,mem,cur⟩ := start
  have eq := det pc w op.encode mem code
  subst w
  have here : Cursor E.code a a.regs._PC op.encode := by rw [pos]; exact cur
  refine ⟨op,align,by rw [pos]; exact placed,?_,by rw [pre]; exact here,plain,by rw [pre]; exact safe here,?_⟩
  · rw [pre,pos]; exact code
  · rw [nd]; trivial

theorem paciasp {pc : BitVec 64} {align : Nat} (run : Run E 1 a b) (det : CodeDet E.code) (start : At E pc a)
    (code : E.code pc Listing.Op.paciasp.encode) (placed : plan pc = some (.paciasp,align)) : Recorded plan E P 1 a b :=
  single run det start code placed (by decide +kernel) paciaspNoRetry rfl

theorem autiasp {pc : BitVec 64} {align : Nat} (run : Run E 1 a b) (det : CodeDet E.code) (start : At E pc a)
    (code : E.code pc Listing.Op.autiasp.encode) (placed : plan pc = some (.autiasp,align))
    (K : Signing (seeReset a).regs) : Recorded plan E P 1 a b :=
  single run det start code placed (by decide +kernel) (fun cur => autiaspNoRetry cur K) rfl

variable {pc nextPC : BitVec 64} {nextW : BitVec 32} {align : Nat} {s u : State} {t : StateSnap}

/-- PACIASP in a generated path. `x` is the signed form of the address in X30. The key is the one of `s`. -/
theorem paciaspAt (good : E.Safe) (det : CodeDet E.code) (sign : Signing (seeReset s).regs)
    (code : E.code pc Listing.Op.paciasp.encode) (next : E.code nextPC nextW) (placed : plan pc = some (.paciasp,align))
    (hnext : pc + 4#64 = nextPC) {x : BitVec 64} (link : x = linkAt s t.g[30] t.sp)
    (user : ∀ i, topBit s ≤ i → (t.g[30]).getLsbD i = false)
    (start : At E pc u) (snap : atSnap s t u) (key : SameKey s u) :
    ∃ v, Run E 1 u v ∧ At E nextPC v ∧ atSnap s ⟨t.g.setIfInBounds 30 x, t.sp, t.fl, t.V⟩ v ∧ Recorded plan E P 1 u v := by
  have here : Here s t.g t.sp t.fl t.V u := ⟨snap, key.1, key.2⟩
  have hg : u.regs.gpr = t.g := snap.2.1
  have hs : u.regs.SP_EL0 = t.sp := snap.2.2.1
  obtain ⟨atPC,w,mem,cur⟩ := id start
  obtain rfl : w = signWord := (det pc w _ mem code).trans (by decide +kernel)
  obtain ⟨v,post,ker⟩ := paciaspStep cur.ready rfl cur.sep (here_signing here sign) (.inr cur.bt)
    (by rw [here_top here]; simp only [hg]; exact user)
  obtain ⟨go,at',there⟩ := here_next good mem next hnext atPC cur here post ker
  simp only [here_link here, hg, hs, ← link] at there
  exact ⟨v,go,at',there.1,paciasp go det start code placed⟩

/-- AUTIASP in a generated path: X30 holds the signed form of `x`, made with the same stack pointer. Then X30 is `x`. -/
theorem autiaspAt (good : E.Safe) (det : CodeDet E.code) (sign : Signing (seeReset s).regs)
    (code : E.code pc Listing.Op.autiasp.encode) (next : E.code nextPC nextW) (placed : plan pc = some (.autiasp,align))
    (hnext : pc + 4#64 = nextPC) {x : BitVec 64} (link : t.g[30] = linkAt s x t.sp)
    (user : ∀ i, topBit s ≤ i → x.getLsbD i = false)
    (start : At E pc u) (snap : atSnap s t u) (key : SameKey s u) :
    ∃ v, Run E 1 u v ∧ At E nextPC v ∧ atSnap s ⟨t.g.setIfInBounds 30 x, t.sp, t.fl, t.V⟩ v ∧ Recorded plan E P 1 u v := by
  have here : Here s t.g t.sp t.fl t.V u := ⟨snap, key.1, key.2⟩
  have hg : u.regs.gpr = t.g := snap.2.1
  have hs : u.regs.SP_EL0 = t.sp := snap.2.2.1
  obtain ⟨atPC,w,mem,cur⟩ := id start
  obtain rfl : w = checkWord := (det pc w _ mem code).trans (by decide +kernel)
  obtain ⟨v,post,ker⟩ := autiaspStep (p := x) cur.ready rfl cur.bt cur.sep (here_signing here sign)
    (by rw [here_top here]; exact user) (by rw [here_link here, hs]; simp only [hg]; exact link)
  obtain ⟨go,at',there⟩ := here_next good mem next hnext atPC cur here post ker
  simp only [hg] at there
  exact ⟨v,go,at',there.1,autiasp go det start code placed (here_signing here sign)⟩
end Recorded

/-- The key after a run is the key before it. -/
theorem _root_.CertiFFI.Card.Walk.Pac.SameKey.run {E : Env} {s u v : State} {n : Nat} (key : SameKey s u) (words : KeyText E)
    (sign : Signing (seeReset s).regs) (go : Run E n u v) : SameKey s v :=
  ⟨agree_comp key.1 go.agree, agree_comp key.2 (run_keeps words go (signing_keeps key.2 sign))⟩

/-- The key after one step at a known place is the key before it, if the word there leaves the key alone. -/
theorem _root_.CertiFFI.Card.Walk.Pac.SameKey.step {E : Env} {s u v : State} {pc : BitVec 64} {w : BitVec 32} (key : SameKey s u)
    (sign : Signing (seeReset s).regs) (code : E.code pc w) (ok : KeyOk w) (start : At E pc u) (go : Run E 1 u v) : SameKey s v := by
  obtain ⟨xs, ks, os, path, len, each⟩ := go.path 0 (OSWitness.Standard.v1QuietK 1 0)
  refine ⟨agree_comp key.1 go.agree, agree_comp key.2 (path_keeps (E := E) path (fun st h => ⟨each st h, w, ?_, ok⟩) (signing_keeps key.2 sign))⟩
  cases path with
  | nil => cases h
  | cons pre one tail =>
    cases tail with
    | cons _ _ _ => simp at len
    | nil =>
      cases List.mem_singleton.mp h
      rw [pre, start.1]; exact code

/-- The key after a recorded run is the key before it, if every instruction that the plan allows leaves the key alone. -/
theorem _root_.CertiFFI.Card.Walk.Pac.SameKey.recorded {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {s u v : State} {n : Nat}
    (key : SameKey s u) (sign : Signing (seeReset s).regs) (rows : ∀ p op align, plan p = some (op,align) → KeyOk op.encode)
    (go : Run E n u v) (log : Recorded plan E scope n u v) : SameKey s v := by
  obtain ⟨xs, ks, os, path, -, each⟩ := log.visits 0 (OSWitness.Standard.v1QuietK 1 0)
  refine ⟨agree_comp key.1 go.agree, agree_comp key.2 (path_keeps (E := E) path (fun st h => ?_) (signing_keeps key.2 sign))⟩
  obtain ⟨inside, -, op, align, row, seen⟩ := each st h
  exact ⟨inside, _, seen.code, rows _ op align row⟩

/-- A path without signing, proved as before, also keeps the key: it can stand between two paths that sign. -/
theorem RecordedContractN.keeps {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {n : Nat} {pc next : BitVec 64}
    {P Q : State → Prop} {s : State} (words : KeyText E) (sign : Signing (seeReset s).regs)
    (h : RecordedContractN plan E scope n pc next P Q) :
    RecordedContractN plan E scope n pc next (fun u => P u ∧ SameKey s u) (fun v => Q v ∧ SameKey s v) := by
  rintro u start ⟨pre,key⟩
  obtain ⟨v,go,at',post,log⟩ := h u start pre
  exact ⟨v,go,at',⟨post,key.run words sign go⟩,log⟩

theorem _root_.CertiFFI.Card.Walk.Pac.SameKey.refl (s : State) : SameKey s s :=
  ⟨fun l _ => LocAlg.copy_self l _, fun l _ => LocAlg.copy_self l _⟩
end CertiFFI.Card.Entry

namespace CertiFFI.Card.Walk.OpStep
export CertiFFI.Card.Walk.Pac (stepBti stepBtiTimed stepPaciasp stepAutiasp)
end CertiFFI.Card.Walk.OpStep
end
