/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.ReturnedAgreement

/-! Convert a functional theorem into a rule for attaching its postcondition
to a recorded execution. Retain the original quantified parameters, side
conditions and result witnesses. Only the final execution contract changes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open OSWitness.Linux IsaWitness.Std
set_option autoImplicit false

def omitPC (plan : AccessPlan) (dst : BitVec 64) : AccessPlan :=
  fun pc => if pc = dst then none else plan pc

def Attach (F : Env) (entry dst : BitVec 64) (A Q : State → Prop) :=
  ∀ {E : Env} {stop : BitVec 64} {plan : AccessPlan} {scope : BitVec 64 → Prop}
    {P R : State → Prop}, LinuxK → F = stopAt E stop → entry ≠ stop → dst ≠ stop →
    RecordedContract (omitPC plan dst) E scope entry dst P R →
    (∀ s, P s → A s) →
    (∀ t, At E dst t → R t → ∃ v, Run E 1 t v ∧ v.regs._PC = stop) →
    RecordedContract plan E scope entry dst P (fun t => R t ∧ Q t)

theorem attachContract {F : Env} {entry dst : BitVec 64} {A Q : State → Prop}
    (c : Contract F entry dst A Q) : Attach F entry dst A Q := by
  intro E stop plan scope P R k eq before ne walk input advance
  subst F
  refine RecordedContract.withReturned k before ne (by simp [omitPC]) ?_ walk c input advance
  intro addr row found
  unfold omitPC at found
  split at found
  · contradiction
  exact found


open OpStep CalleeFrame IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate

/-- When the last PC is the RET instruction, LR restoration in the record
itself supplies the one-step witness. The functional post need not mention LR. -/
theorem Attach.beforeRet {E : Env} {entry pc lr : BitVec 64} {A Q P R : State → Prop}
    {plan : AccessPlan} {scope : BitVec 64 → Prop}
    (f : Attach (stopAt E lr) entry pc A Q) (k : LinuxK)
    (good : E.Safe) (det : CodeDet E.code) (mem : E.code pc retX30Word)
    (start : entry ≠ lr) (exit : pc ≠ lr) (low : lr.toNat < 2^55)
    (walk : RecordedContract (omitPC plan pc) E scope entry pc P R)
    (input : ∀ s, P s → A s) (link : ∀ t, R t → t.regs.gpr[30] = lr) :
    RecordedContract plan E scope entry pc P (fun t => R t ∧ Q t) := by
  refine f k rfl start exit walk input ?_
  intro t atRet h
  let snap : StateSnap := ⟨t.regs.gpr,t.regs.SP_EL0,none,el0ReadByte? (seeReset t)⟩
  have init : atSnap t snap t := ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩
  have lrEq : snap.g[30] = lr := link t h
  obtain ⟨v,last,done,_⟩ := terminalRet good det mem (by rwa [lrEq]) t atRet init
  exact ⟨v,last,done.trans lrEq⟩

/-- The adapter carries a proof transformer. A missing leaf contract or
unsupported theorem shape therefore fails at elaboration. -/
structure FunctionalAdapter (T : Prop) where
  result : Prop
  attach : T → result

namespace FunctionalAdapter
universe u
def leaf {F : Env} {entry dst : BitVec 64} {A Q : State → Prop} :
    FunctionalAdapter (Contract F entry dst A Q) := ⟨Attach F entry dst A Q,attachContract⟩

def binder {α : Sort u} {T : α → Prop} (f : ∀ x, FunctionalAdapter (T x)) :
    FunctionalAdapter (∀ x, T x) :=
  ⟨∀ x, (f x).result,fun h x => (f x).attach (h x)⟩

def witness {α : Sort u} {T : α → Prop} (f : ∀ x, FunctionalAdapter (T x)) :
    FunctionalAdapter (∃ x, T x) :=
  ⟨∃ x, (f x).result,fun h => h.elim fun x hx => ⟨x,(f x).attach hx⟩⟩

def side {P T : Prop} (f : FunctionalAdapter T) : FunctionalAdapter (P ∧ T) :=
  ⟨P ∧ f.result,fun h => ⟨h.1,f.attach h.2⟩⟩


def external {E : Env} {s : State} {dst : BitVec 64} {Q : State → Prop} :
    FunctionalAdapter (∃ n t, Run E n s t ∧ t.regs._PC = dst ∧ Q t) := by
  refine ⟨∀ {plan : AccessPlan} {scope : BitVec 64 → Prop} {m : Nat} {u : State},
    LinuxK → dst = E.ret → Run E m s u → u.regs._PC = dst →
    Recorded plan E scope m s u → Q u ∧ Recorded plan E scope m s u,?_⟩
  rintro ⟨n,t,run,pc,q⟩ plan scope m u k eq walk done log
  have same := terminalAgreement k walk run (done.trans eq) (pc.trans eq)
  exact ⟨same.1.symm ▸ q,log⟩

def build {T : Prop} (h : T)
    (f : FunctionalAdapter T := by
      repeat' first
      | exact FunctionalAdapter.leaf
      | exact FunctionalAdapter.external
      | refine FunctionalAdapter.side ?_
      | refine FunctionalAdapter.witness (fun _ => ?_)
      | refine FunctionalAdapter.binder (fun _ => ?_)) :
    {P : Prop // P} := ⟨f.result,f.attach h⟩

end FunctionalAdapter
end CertiFFI.Card.Entry
end
