/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.CallSafety.Rows

/-! Interpret candidate rows only on a reached prefix. The program supplies
its symbol starts, globals, branch conditions and computed values. Neither
different root IDs nor an omitted window imply any fact about a child. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Assembly
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Rows CertiFFI.Card.Entry.CallSafety.Return
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Machine
set_option autoImplicit false
set_option maxHeartbeats 1000000

structure Context where
  locate : Nat → VA
  globals : Nat → VA
  values : Nat → VA
  active : Nat → Prop

def Context.enabled (c : Context) (guard : Nat) := guard = 0 ∨ c.active guard

/-- The first 32 roots always denote the caller's actual entry registers. -/
def Context.root (c : Context) (s : State) : Nat → VA
  | 0 => s.regs.SP_EL0
  | j+1 => if h : j < 31 then s.regs.gpr[j] else c.globals (j+1)

def Context.address (c : Context) (s : State) (w : Window) (i : Nat) :=
  w.span.addr (c.root s w.root) i

/-- Presence is distinct from knowing the value of a byte. An in-place
operand requires its incoming bytes as well as a write permission. -/
structure WindowOK (v : CertiFFI.Card.Entry.Site) (w : Window) (a : VA) : Prop where
  alignment : Holds v (.aligned a w.align)
  normal : Holds v (.normal a w.span.size)
  read : w.mode ≠ .write → ∀ j < w.span.size,
    (el0ReadByte? (seeReset v.current) (a + BitVec.ofNat 64 j)).isSome
  write : w.mode ≠ .read → Holds v (.window a w.span.size)

variable {E : Env} {k n i : Nat} {pc finish : VA} {s₀ u : State} {t : StateSnap}
  {c : Context} {r : Row} {plan : AccessPlan} {scope : VA → Prop}
  {p : Prefix E k pc s₀ t u} {Q : State → StateSnap → Prop}

/-- Obligations at the live BL, before using any part of the child run.
Argument equations are stated directly on the current machine registers. -/
structure Ready (c : Context) (r : Row) (i : Nat) (p : Prefix E k pc s₀ t u) : Prop where
  reached : Holds p.site (.reached (r.pc (c.locate r.caller)))
  guard : c.enabled r.guard
  args : r.binds i s₀.regs.SP_EL0 u.regs.SP_EL0 (c.root s₀) c.values u.regs.gpr
  sp : Holds p.site (.aligned u.regs.SP_EL0 16)
  stack : Holds p.site (.frame r.depth)
  windows : ∀ w ∈ r.windows, c.enabled w.guard →
    WindowOK p.site w (c.address s₀ w i)

theorem Ready.atWord (h : Ready c r i p) : pc = r.pc (c.locate r.caller) := by
  have a : At E (r.pc (c.locate r.caller)) u := h.reached
  exact p.cursor.1.symm.trans a.1

theorem Ready.snapshot (h : Ready c r i p) :
    r.binds i s₀.regs.SP_EL0 t.sp (c.root s₀) c.values t.g := by
  rw [← p.snap.2.2.1, ← p.snap.2.1]
  exact h.args

theorem Ready.linked (h : Ready c r i p) (a : Arg) (ha : a ∈ r.args)
    (arg : a.reg < 30) :
    a.binds (c.root s₀) c.values i ((link pc t).g[a.reg]'(by omega)) := by
  obtain ⟨lt,b⟩ := h.snapshot.2.2.2 a ha
  have eq := link_arg pc t ⟨a.reg,lt⟩ (by show a.reg ≠ 30; omega)
  change (link pc t).g[a.reg] = t.g[a.reg] at eq
  rw [eq]
  exact b

/-- The same child state, count and continuation witness the postcondition
and access record. The caller proves this for every reachable iteration.
Retain the child record separately so a missing prefix cannot be filled in
by replaying a different path. -/
def Completed (c : Context) (r : Row) (i : Nat) (plan : AccessPlan) (E : Env)
    (scope : VA → Prop) (k length : Nat) (s₀ : State) (Q : State → StateSnap → Prop) : Prop :=
  ∃ pc t u, ∃ p : Prefix E k pc s₀ t u, ∃ v dst out,
    Ready c r i p ∧ Entered plan E scope pc (c.locate r.target) s₀ t u v ∧
    Run E (length - 1) v dst ∧ Recorded plan E scope (length - 1) v dst ∧
    Q v out ∧ Resumed plan E scope k length pc s₀ u out dst

theorem afterRet (good : E.Safe) (det : CodeDet E.code)
    (row : CallRow plan E pc (c.locate r.target)) (h : Ready c r i p)
    (child : Body plan E scope n pc (c.locate r.target) (pc + 4#64) s₀ t u Q) :
    Completed c r i plan E scope k (n+1) s₀ Q := by
  obtain ⟨v,dst,out,ent,run,log,post,res⟩ := joinReturned good det row p child
  exact ⟨pc,t,u,p,v,dst,out,h,ent,run,log,post,res⟩

theorem beforeRet (good : E.Safe) (det : CodeDet E.code)
    (row : CallRow plan E pc (c.locate r.target)) (h : Ready c r i p)
    (ret : RetRow plan E finish) (fetch : ∃ w, E.code (pc + 4#64) w)
    (child : Body plan E scope n pc (c.locate r.target) finish s₀ t u Q)
    (lr : ∀ v w, Q v w → w.g[30] = (link pc t).g[30]) :
    Completed c r i plan E scope k (n+2) s₀ Q := by
  obtain ⟨v,z,dst,out,ent,run,log,_,_,post,step,last,res⟩ :=
    joinBefore good det row ret fetch p child lr
  exact ⟨pc,t,u,p,v,dst,out,h,ent,run.append step,log.append last,post,res⟩

end CertiFFI.Card.Entry.CallSafety.Assembly
end
