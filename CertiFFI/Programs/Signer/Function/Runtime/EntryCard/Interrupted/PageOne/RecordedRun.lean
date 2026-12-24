/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Listing
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Return
public import CertiFFI.Card.Entry.Interrupted
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.Finish
public import CertiFFI.Card.Entry.CallSafety.LoopEnd
public import CertiFFI.Card.Entry.CallSafety.Return
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

/-! The uninterrupted run of the pair, recorded step by step, and the retry of both instructions. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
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
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Pair

def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩
theorem startSnap (s : State) : atSnap s (initial s) s :=
    ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩

/-- The snapshot after the mov. -/
def after0 (t : StateSnap) : StateSnap :=
  ⟨t.g.setIfInBounds (LogicalShift.Orr.operands movX).Rd.toNat
    (LogicalShift.result .LogicalOp_ORR false (LogicalShift.Orr.operands movX) (KitL1.onGpr t.g)).1,
      t.sp, t.fl, t.V⟩

theorem body (s : State) (P : BitVec 64 → Prop) (t : StateSnap) :
    RecordedContractN accessPlan env P 1 (Layout.pc pcA listing 0) (Layout.pc pcA listing 1)
      (atSnap s t) (atSnap s (after0 t)) := by
  intro u cur snap
  have step0 := stepOrrTimed safe det (s₀ := s) (g := t.g)
    (sp := t.sp) (fl := t.fl) (V :=
      t.V) movX (loaded.code 0 (by decide)) (loaded.code 1 (by decide)) (continues_of_ok
        (by decide +kernel)) (by decide +kernel) (by simp [Layout.pc, BitVec.add_assoc])
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨v0,_,r0,a0,s0⟩ := step0 u cur snap
  have h0 := Recorded.noData (P := P) r0 det cur (op := listing.op 0)
    (loaded.code 0 (by decide)) (loaded.planAt 0 (by decide))
    (by decide +kernel) (by decide +kernel) rfl
  exact ⟨v0,r0,a0,s0,h0⟩

/-- The end of the run: X0 holds X1, everything else a program sees is as at the start. -/
def result (s : State) : StateSnap :=
    { initial s with g := s.regs.gpr.setIfInBounds 0 s.regs.gpr[1] }

theorem recorded : ∃ dst, Run env 2 sB dst ∧ Recorded accessPlan env (fun _ => False) 2 sB dst ∧
    dst.regs._PC = env.ret ∧ atSnap sB (result sB) dst := by
  have start : Region.At env (Layout.pc pcA listing 0) sB := by rw [pc0]; exact atStart
  obtain ⟨u,pathRun,cursor,snap,log⟩ :=
    body sB (fun _ => False) (initial sB) sB start (startSnap sB)
  have write0 : (after0 (initial sB)).g = sB.regs.gpr.setIfInBounds 0 sB.regs.gpr[1] := by
    have h := Transfer.copyX sB.regs.gpr 1 0 (by decide)
    exact congrArg (fun z => sB.regs.gpr.setIfInBounds 0 z) h
  have x30 : (after0 (initial sB)).g[30] = sB.regs.gpr[30] := by
    simp (disch := omega) only [write0, Vector.getElem_setIfInBounds_ne]
  have finish : ∀ dst, atSnap sB (after0 (initial sB)) dst → atSnap sB (result sB) dst := by
    intro dst h
    exact ⟨h.1, h.2.1.trans write0, h.2.2.1, trivial, h.2.2.2.2⟩
  exact CertiFFI.Card.Entry.CallSafety.Finish.atRet (i := 1) (out := after0 (initial sB))
    loaded safe det (by decide +kernel) pathRun cursor snap log retLow link x30 finish (by rfl)

/-! ## Both instructions may be interrupted and retried -/
theorem retry0 : Interrupted.Retry (.orr movX) 1 := by
  intro E Q p _
  have w : (Listing.Op.orr movX).encode = movWord := by decide +kernel
  rw [w]
  refine ⟨by decide +kernel, .inl movNR, .inr ?_⟩
  intro m a _ _ _ _ g _
  exact (movSite g.kit g.reads g.bt).atInput g.kit a
theorem retry1 : Interrupted.Retry (.ret ⟨30#5⟩) 1 := by
  intro E Q p _
  have w : (Listing.Op.ret ⟨30#5⟩).encode = retWord := by decide +kernel
  rw [w]
  exact ⟨by decide +kernel, .inl retNR, .inl (.ret (by decide +kernel))⟩
theorem planned {base : Listing.Text → BitVec 64} {width : Listing.Text → Nat → Nat}
    {ts : List Listing.Text} {q : BitVec 64} {op : Listing.Op} {d : Nat}
    (h : Layout.plan base width ts q = some (op, d)) :
    ∃ t ∈ ts, ∃ i < t.count, op = t.op i ∧ d = width t i := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
    simp only [Layout.plan] at h
    split at h
    · rename_i hit
      cases h
      exact ⟨t, .head _, _, hit.1, rfl, rfl⟩
    · obtain ⟨u, mem, rest⟩ := ih h
      exact ⟨u, .tail _ mem, rest⟩
theorem retries : ∀ pc op d, accessPlan pc = some (op, d) → Interrupted.Retry op d := by
  intro pc op d h
  obtain ⟨t, mem, i, hi, rfl, rfl⟩ := planned h
  obtain rfl := List.mem_singleton.mp mem
  match i, hi with
  | 0, _ => exact @retry0
  | 1, _ => exact @retry1
  | _ + 2, h => exact fun _ => absurd h (by simp [listing])
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Pair
end
