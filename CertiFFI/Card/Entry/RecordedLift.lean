/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLookup
import CertiFFI.Card.Entry.NopRetry
public import CertiFFI.Card.Walk.TerminalRet

open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {n m : Nat} {a b c : State}

theorem append (left : Recorded plan E P n a b) (right : Recorded plan E P m b c) :
    Recorded plan E P (n + m) a c := by
  refine ⟨left.run.append right.run, ?_⟩
  intro main k
  obtain ⟨xs, _, _, path, len, first⟩ := left.visits main k
  obtain ⟨ys, _, _, next, size, last⟩ := right.visits main k
  obtain ⟨ks, os, join⟩ := Table.concat path next
  refine ⟨xs ++ ys, ks, os, join, by rw [List.length_append, len, size], ?_⟩
  intro p mem
  rcases List.mem_append.mp mem with h | h
  · exact first p h
  · obtain ⟨inside, walk, row⟩ := last p h
    exact ⟨inside, left.run.walk.trans walk, row⟩

open CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.UserView KitMem S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl.Forms

theorem one (run : SysRun E 1 a b)
    (row : ∀ p : RunStep, p.pre = a → Within E p → ∃ op align,
      plan a.regs._PC = some (op,align) ∧ Retired E P p op align) :
    Recorded plan E P 1 a b := by
  refine ⟨run, ?_⟩
  intro main k
  obtain ⟨xs,ks,os,path,len,each⟩ := run.path main k
  cases xs with
  | nil => cases len
  | cons p tail =>
    have nil : tail = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
    subst tail
    refine ⟨_,_,_,path,rfl,?_⟩
    intro q h
    have eq := List.mem_singleton.mp h
    subst q
    have pre : p.pre = a := by cases path with | cons pos _ _ => exact pos
    refine ⟨each p h, ?_, ?_⟩
    · rw [pre]; exact .refl _
    · rw [pre]; exact row p pre (each p h)

theorem noData {pc : BitVec 64} {op : Listing.Op} {align : Nat}
    (run : Run E 1 a b) (det : CodeDet E.code) (start : At E pc a)
    (code : E.code pc op.encode) (placed : plan pc = some (op,align))
    (plain : op.encode.extractLsb' 12 20 ≠ 0xD69F0#20)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true) (nd : shape op = .noData) :
    Recorded plan E P 1 a b := by
  apply one run.toSysRun
  intro p pre _
  obtain ⟨pos,w,mem,cur⟩ := start
  have eq := det pc w op.encode mem code
  subst w
  refine ⟨op,align,by rw [pos]; exact placed,?_,?_,plain,RetrySafe.of_word nr,?_⟩
  · rw [pre,pos]; exact code
  · rw [pre,pos]; exact cur
  · rw [nd]; trivial

variable {pc target : BitVec 64} {align : Nat}

/-- Count the same timed NOP visit, with no data access. -/
theorem nop {pc : BitVec 64} {align : Nat}
    (run : Run E 1 a b) (det : CodeDet E.code) (start : At E pc a)
    (code : E.code pc Listing.Op.nop.encode) (placed : plan pc = some (.nop,align)) :
    Recorded plan E P 1 a b := by
  apply one run.toSysRun
  intro p pre _
  obtain ⟨pos,w,mem,cur⟩ := start
  have eq := det pc w Listing.Op.nop.encode mem code
  subst w
  have here : Cursor E.code p.pre p.pre.regs._PC Listing.Op.nop.encode := by
    rw [pre,pos]
    exact cur
  refine ⟨.nop,align,by rw [pos]; exact placed,?_,here,by decide +kernel,nopNoRetry here,trivial⟩
  rw [pre,pos]
  exact code

/-- Internal RET to a code-backed continuation. Use stepReturn for E.ret. -/
theorem stepRet (good : E.Safe) (det : CodeDet E.code) (site : RetSite E pc target)
    (start : At E pc a) (lr : a.regs.gpr[30] = target)
    (placed : plan pc = some (.ret retX30Fields,align)) :
    ∃ b, Run E 1 a b ∧ At E target b ∧ RetPost a b retX30Fields ∧
      Recorded plan E P 1 a b := by
  obtain ⟨t,run,atEnd,post,_⟩ := step_ret_at good det site start lr
  exact ⟨t,run,atEnd,post,noData (op := .ret retX30Fields) run det start site.mem placed (by decide) (by decide) rfl⟩

theorem stepBl {w : BitVec 32} {imm : BitVec 26}
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (start : At E pc a) (placed : plan pc = some (.bl imm,align))
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20) :
    ∃ b, Run E 1 a b ∧ At E target b ∧ BlPost a b imm ∧ Recorded plan E P 1 a b := by
  obtain ⟨t,run,atEnd,post,_⟩ := step_bl_at good det site start
  have enc : (Listing.Op.bl imm).encode = w := site.enc
  refine ⟨t,run,atEnd,post,noData run det start ?_ placed ?_ ?_ rfl⟩
  · rw [enc]; exact site.mem
  · rw [enc]; exact plain
  · rw [enc]; exact site.nr

/-- Embed a separately checked local plan into the caller's plan. Only
defined entries have to agree. The child path and walk evidence are unchanged. -/
theorem extend {localPlan : AccessPlan} (child : Recorded localPlan E P m b c)
    (placed : ∀ pc row, localPlan pc = some row → plan pc = some row) :
    Recorded plan E P m b c := by
  refine ⟨child.run, ?_⟩
  intro main k
  obtain ⟨xs,ks,os,path,len,each⟩ := child.visits main k
  refine ⟨xs,ks,os,path,len,?_⟩
  intro p mem
  obtain ⟨inside,walk,op,width,pos,proof⟩ := each p mem
  exact ⟨inside,walk,op,width,placed _ _ pos,proof⟩

/-- The child supplies the path from the BL post-state to the resume PC.
The child proof must establish any required RET separately.
The caller supplies only the prefix before BL. The returned record supports
lookupWithWalk on both sides of the call, including repeated call sites. -/
theorem call {w : BitVec 32} {imm : BitVec 26} {post : State → Prop}
    (prior : Recorded plan E P n a b)
    (good : E.Safe) (det : CodeDet E.code) (site : BlSite E pc target w imm)
    (start : At E pc b) (placed : plan pc = some (.bl imm,align))
    (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (child : ∀ s, Run E 1 b s → At E target s → BlPost b s imm →
      ∃ t, Run E m s t ∧ At E (pc + 4#64) t ∧ post t ∧ Recorded plan E P m s t) :
    ∃ t, Run E (1 + m) b t ∧ At E (pc + 4#64) t ∧ post t ∧
      Recorded plan E P (n + 1 + m) a t := by
  obtain ⟨s,step,entry,bp,bl⟩ := stepBl (P := P) good det site start placed plain
  obtain ⟨t,run,resume,done,log⟩ := child s step entry bp
  exact ⟨t,step.append run,resume,done,(prior.append bl).append log⟩

/-- Terminal RET X30 to the external return PC. No fetch at E.ret is needed. -/
theorem stepReturn {s₀ : State} {v : StateSnap}
    (good : E.Safe) (det : CodeDet E.code) (mem : E.code pc retX30Word)
    (low : v.g[30].toNat < 2 ^ 55) (lr : v.g[30] = E.ret)
    (start : At E pc a) (snap : atSnap s₀ v a)
    (placed : plan pc = some (.ret retX30Fields,align)) :
    ∃ b, Run E 1 a b ∧ b.regs._PC = E.ret ∧ atSnap s₀ v b ∧
      Recorded plan E P 1 a b := by
  obtain ⟨t,run,done,post⟩ := terminalRet good det mem low a start snap
  exact ⟨t,run,done.trans lr,post,
    noData (op := .ret retX30Fields) run det start mem placed (by decide) (by decide) rfl⟩

end CertiFFI.Card.Entry.Recorded
end
