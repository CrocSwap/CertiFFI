/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLoop
public import CertiFFI.Card.Walk.TerminalRet
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableChildRun
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectSeg0
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectSeg1
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectSeg2
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectSeg3

open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtTableSelect CtTableSelectBlocks CtTableSelectRecorded
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {E : Env} {plan : AccessPlan} {P : VA → Prop} {base leaf : VA}

structure TableCode (E : Env) (plan : AccessPlan) (base leaf : VA) : Prop where
  code : CodeAt E base
  put : ∀ k < count, plan (pcAt base k) = some (operands k,8)
  call : BlSite E (pcAt base 21) (gp base 0) (words 21) 67108800
  child : ChildCode E plan base leaf
  resume : RetSite E (gp base 22) (pcAt base 22)
  exit : E.code (pcAt base 40) retX30Word
  retLow : E.ret.toNat < 2^55
  low : (Table.destination (pcAt base 25) 524278#19).toNat < 2^55

def test (E : Env) (base : VA) (next : Nat) : WP := fun Q a =>
  ∃ fl V, atState a a.regs.gpr a.regs.SP_EL0 (some fl) V a ∧
    (if condHolds 1#4 fl then Table.destination (pcAt base 25) 524278#19
      else pcAt base 25 + 4#64) = pcAt base next ∧
    ∀ t, At E (pcAt base next) t → atState a a.regs.gpr a.regs.SP_EL0 (some fl) V t → Q t

theorem testSound (w : World E plan P) (c : TableCode E plan base leaf)
    (next : Nat) (lt : next < count) :
    Sound E plan P 1 (pcAt base 25) (pcAt base next) (test E base next) := by
  intro Q a start h
  obtain ⟨fl,V,init,eq,k⟩ := h
  obtain ⟨word,hw⟩ := c.code.2 next lt
  have mem := c.code.1 25 (by decide)
  obtain ⟨t,_,r,last,post⟩ := stepBcondTimed (fl := fl) (s₀ := a) (g := a.regs.gpr)
    (sp := a.regs.SP_EL0) (V := V) w.good w.det ⟨524278,1⟩
    mem hw (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) c.low eq a start init
  exact ⟨t,r,last,k t last post,Recorded.noData (op := operands 25)
    r w.det start mem (c.put 25 (by decide)) (by decide) (by decide +kernel) rfl⟩

def scan (E : Env) (P : VA → Prop) (base leaf : VA) (next : Nat) :=
  seq (pre1 E P base) (seq (bl 67108800) (seq (groupMove E P base leaf (pcAt base 22))
    (seq (pre2 E P base) (test E base next))))

theorem scanSound (w : World E plan P) (c : TableCode E plan base leaf)
    (next : Nat) (lt : next < count) :
    Sound E plan P 86 (pcAt base 15) (pcAt base next) (scan E P base leaf next) :=
  (blockSound1 w c.code c.put).chain
    ((link w c.call (c.put 21 (by decide)) (by decide)).chain
    ((groupSound w c.child c.resume).chain
    ((blockSound2 w c.code c.put).chain (testSound w c next lt))))

def scans (E : Env) (P : VA → Prop) (base leaf : VA) : Nat → WP
  | 0 => scan E P base leaf 26
  | n+1 => seq (scan E P base leaf 15) (scans E P base leaf n)

theorem scansSound (w : World E plan P) (c : TableCode E plan base leaf) :
    Sound E plan P (15*86) (pcAt base 15) (pcAt base 26) (scans E P base leaf 14) := by
  intro Q a start h
  let inv : Nat → State → Prop := fun i s => if i = 15 then At E (pcAt base 26) s ∧ Q s
    else At E (pcAt base 15) s ∧ scans E P base leaf (14 - i) Q s
  have step : ∀ i < 15, ∀ s, inv i s →
      ∃ t, Run E 86 s t ∧ Recorded plan E P 86 s t ∧ inv (i+1) t := by
    intro i hi s stepIn
    simp only [inv,ite_eq_right (by omega : ¬ i = 15)] at stepIn
    by_cases last : i = 14
    · subst i
      obtain ⟨t,r,cur,post,log⟩ := scanSound w c 26 (by decide) Q s stepIn.1 stepIn.2
      exact ⟨t,r,log,cur,post⟩
    have rest := stepIn.2
    rw [show 14 - i = (14 - (i+1))+1 by omega,scans] at rest
    obtain ⟨t,r,cur,post,log⟩ := scanSound w c 15 (by decide)
      (scans E P base leaf (14 - (i+1)) Q) s stepIn.1 rest
    refine ⟨t,r,log,?_⟩
    simp only [inv,ite_eq_right (by omega : ¬ i+1 = 15)]
    exact ⟨cur,post⟩
  obtain ⟨t,r,log,last⟩ := Recorded.loop (inv := inv) (a := a) ⟨start,h⟩ step
  exact ⟨t,r,last.1,last.2,log⟩

def body (E : Env) (P : VA → Prop) (base leaf : VA) :=
  seq (pre0 E P base) (seq (scans E P base leaf 14) (pre3 E P base))

def entryPre (E : Env) (P : VA → Prop) (base leaf : VA) :=
  body E P base leaf (fun s => s.regs.gpr[30] = E.ret)

theorem tableSound (w : World E plan P) (c : TableCode E plan base leaf)
    {a : State} (start : At E (pcAt base 0) a) (h : entryPre E P base leaf a) :
    ∃ t, Run E 1320 a t ∧ t.regs._PC = E.ret ∧ Recorded plan E P 1320 a t := by
  have front : Sound E plan P 1319 (pcAt base 0) (pcAt base 40) (body E P base leaf) :=
    (blockSound0 w c.code c.put).chain ((scansSound w c).chain (blockSound3 w c.code c.put))
  obtain ⟨s,r,cur,lr,prior⟩ := front (fun s => s.regs.gpr[30] = E.ret) a start h
  let v : StateSnap := ⟨s.regs.gpr,s.regs.SP_EL0,none,IsaWitness.Std.Translate.el0ReadByte? (seeReset s)⟩
  have snap : atSnap s v s := ⟨Walks.refl _,rfl,rfl,trivial,fun _ _ => rfl⟩
  have eq : v.g[30] = E.ret := lr
  obtain ⟨t,last,stop,_⟩ := terminalRet w.good w.det c.exit (v := v)
    (by rw [eq]; exact c.retLow) s cur snap
  have row := Recorded.noData (P := P) (op := .ret retX30Fields)
    last w.det cur c.exit (c.put 40 (by decide)) (by decide) (by decide +kernel) rfl
  exact ⟨t,r.append last,stop.trans eq,prior.append row⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
