/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Example.TotalBody

@[expose] public noncomputable section
namespace CertiFFI.Programs.Example.Demo.total
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def abi : Certify.Shape := ⟨0, some 1, 0, 0⟩

def Spec (img : Image) (shape : Certify.Shape) (f : List (BitVec 64) → BitVec 64) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : List (BitVec 64)),
    Loaded img plan E → E.Safe → CodeDet E.code → At E img.totalPC s →
    Input s xs → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E (4 + 4 * xs.length) s dst ∧
      Recorded plan E (dataScope s xs) (4 + 4 * xs.length) s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f xs) dst

theorem prove (img : Image) (shape : Certify.Shape) (f : List (BitVec 64) → BitVec 64)
    (fit : shape = abi) (inv : List (BitVec 64) → BitVec 64) (init : 0 = inv [])
    (step : ∀ p a, inv p + a = inv (p ++ [a])) (exitEq : ∀ ys, inv ys = f ys) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s xs l good det start inp low lr
  have body : RecordedContractN plan E (dataScope s xs) (3 + xs.length * 4)
      (site img 0) (site img 7) (fun u => u = s) (Head s xs.length xs.length (f xs)) := by
    refine Loop.array (enterCost := 3) (head := site img 3) xs inv f (· + ·) 0 (Head s xs.length)
      (Head s xs.length xs.length) 4 init step exitEq ?_ ?_ ?_ ?_
    · intro h
      simpa [h] using beginLoop l good det inp
    · intro h
      simpa [Nat.ne_of_gt h] using beginLoop l good det inp
    · intro i hi
      simpa [hi] using iteration l good det inp i (by omega) (inv (xs.take i))
    · intro i hi
      simpa [hi] using iteration l good det inp i (by omega) (inv (xs.take i))
  have first : At E (site img 0) s := by simpa [site,Layout.pc,listing] using start
  obtain ⟨u,run,atRet,⟨g,snap,preserved,value,_,_⟩,log⟩ := body s first rfl
  let t : StateSnap := ⟨g,s.regs.SP_EL0,none,(initial s).V⟩
  have p : Return.Prefix E (3 + xs.length * 4) (site img 7) s t u :=
    ⟨run.toSysRun,atRet,snap⟩
  have row : Return.RetRow plan E (site img 7) :=
    ⟨l.code 7 (by decide), width 7, l.planAt 7 (by decide)⟩
  obtain ⟨dst,_,stop,out,ret,trace⟩ := Return.terminal (scope := dataScope s xs)
    good det row p low ((preserved 30 (by decide) (by decide)).trans lr)
  rw [show 4 + 4 * xs.length = 3 + xs.length * 4 + 1 by omega]
  exact ⟨dst,run.append ret,log.append trace,stop,g,out,preserved,value⟩

end CertiFFI.Programs.Example.Demo.total

namespace CertiFFI.Programs.Example
open CertiFFI

def total (xs : List U) : U := xs.foldl (· + ·) 0
certify Demo.total (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi
  loop xs.prefix p => total p
  models total by all_goals simp [total, List.foldl_append]

end CertiFFI.Programs.Example
end
