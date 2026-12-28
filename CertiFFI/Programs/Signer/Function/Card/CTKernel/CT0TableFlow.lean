/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedLift
public import CertiFFI.Card.Walk.ReplayAccess
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
set_option autoImplicit false

abbrev WP := (State → Prop) → State → Prop

structure World (E : Env) (plan : AccessPlan) (P : VA → Prop) : Prop where
  good : E.Safe
  det : CodeDet E.code

variable {E : Env} {plan : AccessPlan} {P : VA → Prop}
  {n m : Nat} {src mid dst : VA} {f g : WP}

def Sound (E : Env) (plan : AccessPlan) (P : VA → Prop) (n : Nat) (src dst : VA) (f : WP) :=
  ∀ (Q : State → Prop) (a : State), At E src a → f Q a →
    ∃ t, Run E n a t ∧ At E dst t ∧ Q t ∧ Recorded plan E P n a t

def seq (f g : WP) : WP := fun Q => f (g Q)

theorem Sound.chain (x : Sound E plan P n src mid f) (y : Sound E plan P m mid dst g) :
    Sound E plan P (n+m) src dst (seq f g) := by
  intro Q a start h
  obtain ⟨b,r,cur,post,left⟩ := x (g Q) a start h
  obtain ⟨t,u,last,out,right⟩ := y Q b cur post
  exact ⟨t,r.append u,last,out,left.append right⟩

def ret (dst : VA) : WP := fun Q a =>
  a.regs.gpr[30] = dst ∧ ∀ t, RetPost a t retX30Fields → Walks (seeReset a) (seeReset t) → Q t

theorem returning (w : World E plan P) (site : RetSite E src dst)
    (placed : plan src = some (.ret retX30Fields,8)) :
    Sound E plan P 1 src dst (ret dst) := by
  intro Q a start h
  obtain ⟨t,r,last,post,log⟩ := Recorded.stepRet (P := P) w.good w.det site start h.1 placed
  exact ⟨t,r,last,h.2 _ post r.walk,log⟩

def bl (imm : BitVec 26) : WP := fun Q a => ∀ b, BlPost a b imm → Walks (seeReset a) (seeReset b) → Q b

theorem link (w : World E plan P) {word : BitVec 32} {imm : BitVec 26}
    (site : BlSite E src dst word imm) (placed : plan src = some (.bl imm,8))
    (plain : word.extractLsb' 12 20 ≠ 0xD69F0#20) :
    Sound E plan P 1 src dst (bl imm) := by
  intro Q a start h
  obtain ⟨t,r,last,post,log⟩ := Recorded.stepBl (P := P) w.good w.det site start placed plain
  exact ⟨t,r,last,h _ post r.walk,log⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
