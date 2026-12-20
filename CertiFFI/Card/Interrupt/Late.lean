/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.GprReplay
public import CertiFFI.Card.Interrupt.RegPair

/-! Exclude an early end at EL0 on the reference side. Until the memory
call only the occurrence counters change. There is no equality between
the memories or choices of the two runs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Mem (accGPRProg accGPR0 accSites)
set_option autoImplicit false

def Late (G : Regs → Prop) (mem : Memory) (p : Prog) : Prop :=
  ∀ s t : State, G s.regs → s.mem = mem →
    p.run s = .error (.User (.Error_ExceptionTaken ())) t → t.regs.PSTATE.EL ≠ 0#2

def LateCalls (G : Regs → Prop) (mem : Memory) (op : MemOp)
    (allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop) : Prop :=
  ∀ tc v (s : State), G s.regs → s.mem = mem →
    ∀ {α : Type} (m : AccessDescriptor → Mem.Call α), allow m →
      ∀ t, (m (accGPR0 op false false tc v s.regs)).run s =
        .error (.User (.Error_ExceptionTaken ())) t → t.regs.PSTATE.EL ≠ 0#2

theorem skipMem (ks : List Nat) (s : State) : (skipState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (bumpState k s)

theorem noThrow {p : Prog} (post : RegisterTail p) (s t : State) :
    p.run s ≠ .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨draws,calls,nr⟩ := post
  induction draws generalizing s with
  | done => rw [IsaWitness.Std.Prog.run_done]; simp
  | setRegs _ ih =>
    cases calls with | setRegs ck =>
    cases nr with | setRegs n =>
    rw [IsaWitness.Std.Prog.run_setRegs]
    exact ih _ ck n
  | bump _ ih =>
    cases calls with | bump ck =>
    cases nr with | bump n =>
    rw [IsaWitness.Std.Prog.run_bump]
    exact ih _ ck n
  | skip _ ih =>
    cases calls with | skip ck =>
    cases nr with | skip n =>
    rw [IsaWitness.Std.Prog.run_skip]
    exact ih _ ck n
  | peek _ ih =>
    cases calls with | peek ck =>
    cases nr with | peek n =>
    rw [IsaWitness.Std.Prog.run_peek]
    exact ih _ _ (ck _) (n _)
  | choose site _ _ => cases site
  | test _ _ l r =>
    cases calls with | test cl cr =>
    cases nr with | test nl nr =>
    rw [IsaWitness.Std.Prog.run_test]
    split
    · exact l _ cl nl
    · exact r _ cr nr
  | call _ _ =>
    cases calls with | call kind _ => cases kind s
  | raise => cases nr

variable {G : Regs → Prop} {mem : Memory} {op : MemOp}
  {allow : ∀ {α : Type}, (AccessDescriptor → Mem.Call α) → Prop}

theorem lateBody {acc : AccessDescriptor}
    (late : ∀ s : State, G s.regs → s.mem = mem →
      ∀ {α : Type} (m : AccessDescriptor → Mem.Call α), allow m →
        ∀ t, (m acc).run s = .error (.User (.Error_ExceptionTaken ())) t →
          t.regs.PSTATE.EL ≠ 0#2)
    {K : AccessDescriptor → Prog} (shape : DescriptorBody G @allow RegisterTail K) :
    Late G mem (K acc) := by
  induction shape with
  | @bump site _ _ ih =>
    intro s t g same run
    rw [IsaWitness.Std.Prog.run_bump] at run
    exact ih (bumpState site s) _ g same run
  | skip _ ih =>
    intro s t g same run
    rw [IsaWitness.Std.Prog.run_skip] at run
    exact ih _ _ (by rw [IsaWitness.Std.skipState_regs]; exact g) ((skipMem _ _).trans same) run
  | peek _ ih =>
    intro s t g same run
    rw [IsaWitness.Std.Prog.run_peek] at run
    exact ih s.regs g _ _ g same run
  | @test c _ _ _ _ l r =>
    intro s t g same run
    rw [IsaWitness.Std.Prog.run_test] at run
    cases eq : c s <;> simp only [eq,Bool.false_eq_true,↓reduceIte] at run
    · exact r s g eq _ _ g same run
    · exact l s g eq _ _ g same run
  | @call α m k ok post =>
    intro s t g same run
    rw [IsaWitness.Std.Prog.run_call] at run
    split at run
    · exact absurd run (noThrow (post _) _ _)
    · rename_i err u eq
      cases run
      exact late s g same m ok _ eq

theorem lateAccess {r : Regs} {p : Prog}
    (calls : LateCalls (fun x => x = r) mem op @allow)
    (shape : AccessProgram (fun x => x = r) @allow op p) :
    p.DrawsSafe → Late (fun x => x = r) mem p := by
  induction shape with
  | @bump site _ _ ih =>
    intro safe s t g same run
    rw [IsaWitness.Std.Prog.run_bump] at run
    exact ih safe (bumpState site s) _ g same run
  | peek _ ih =>
    intro safe s t g same run
    rw [IsaWitness.Std.Prog.run_peek] at run
    exact ih s.regs g (safe _) _ _ g same run
  | @descriptor tc k body =>
    intro safe s t g same run
    let u := Undef.model ModelGen.AccessDescriptor
    have pureDraw : u.Pure := safe.1
    obtain ⟨v,hv⟩ := pureDraw (nextLabel 769 s) (bumpState 769 s)
    unfold accGPRProg at run
    rw [IsaWitness.Std.Prog.run_choose,hv] at run
    simp only [IsaWitness.Std.Prog.run_skip,IsaWitness.Std.Prog.run_peek,
      IsaWitness.Std.skipState_regs] at run
    let x := bumpState 769 s
    have eq : x.regs = r := g
    have h : Late (fun y => y = r) mem (k (accGPR0 op false false tc v x.regs)) := by
      apply lateBody _ body
      intro y hy memY α m ok
      rw [eq,← show y.regs = r from hy]
      exact calls tc v y hy memY m ok
    exact h (skipState (accSites x.regs) x) t
      ((IsaWitness.Std.skipState_regs _ _).trans eq) ((skipMem _ _).trans same) run

end CertiFFI.Card.Interrupt.Replay
end
