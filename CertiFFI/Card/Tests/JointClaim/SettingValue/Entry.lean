/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.SettingValue.Loop
/-! From the first instruction to the loop, or to the end if the list has no entry. -/
noncomputable section
namespace CertiFFI.Card.Tests.SettingValue
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Entry.CallSafety.Claim.Joint (Rest CallSite Far History Comes Owed Behaves Known Own)
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Release.Export.Entry.CallSafety.Claim.Library (Frame)
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
open Steps.setting_value


/-! The way of an empty list has its own names for the same states. -/
theorem same1 (t : StateSnap) : path0.after1 image t = path1.after1 image t := rfl
theorem same3 (t : StateSnap) : path0.after3 image t = path1.after3 image t := rfl
theorem same4 (t : StateSnap) (d : BitVec 64) : path0.after4 image t d = path1.after4 image t d := rfl
theorem g17 (t : StateSnap) (d : BitVec 64) : (path0.after17 image t d).g = (path1.after4 image t d).g.setIfInBounds 0 0#64 :=
  congrArg (fun z => (path1.after4 image t d).g.setIfInBounds 0 z) (Transfer.zeroX _ 0)
theorem sp18 (t : StateSnap) (d : BitVec 64) : (path0.after18 image t d).sp = (path1.after4 image t d).sp := rfl
theorem V18 (t : StateSnap) (d : BitVec 64) : (path0.after18 image t d).V = (path1.after4 image t d).V := rfl
theorem sp14 (t : StateSnap) (d a b : BitVec 64) : (path0.after14 image t d a b).sp = (path1.after4 image t d).sp := rfl
theorem V14 (t : StateSnap) (d a b : BitVec 64) : (path0.after14 image t d a b).V = (path1.after4 image t d).V := rfl
theorem out0g (t : StateSnap) (d a b c e : BitVec 64) : (path0.out image t d a b c e).g =
    ((((path0.after17 image t d).g.setIfInBounds 19 a).setIfInBounds 20 b).setIfInBounds 29 c).setIfInBounds 30 e := rfl
theorem out0sp (t : StateSnap) (d a b c e : BitVec 64) : (path0.out image t d a b c e).sp = (path1.after4 image t d).sp + BitVec.ofInt 64 32 := rfl
theorem out0V (t : StateSnap) (d a b c e : BitVec 64) : (path0.out image t d a b c e).V = (path1.after4 image t d).V := rfl

/-- From the entry on. -/
theorem from_entry {plan : AccessPlan} {E : Env} {s : State} {own : Own} {P : BitVec 64 → Prop} {fars : List Far} {Done : History → State → Prop} {es : List Item} {name : List (BitVec 8)}
    (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (given : Given own.whole P E s es name) (same : ∀ h q, own.bytes h q ↔ own.whole q)
    (assume : ∀ h v, Comes .quiet fars own E s (.at_ 0x10008880) .call callPC strcmpPC h v → Owed E s (.at_ 0x10008880) .call strcmpPC 512 v → (Known.contract own h .strcmp).Owes 512 E v →
      Behaves .quiet false .call (Known.contract own h .strcmp) E 512 v own h)
    (atCall : ∀ out : StateSnap, out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 32 → CallSite plan E fars s 0 callPC strcmpPC 512 out)
    (fin : ∀ hist out, AtEnd own.whole s (pick name es) out → Rest plan E P fars Done s hist (Steps.setting_value.site image 16) out) :
    Rest plan E P fars Done s [] (Steps.setting_value.site image 0) (initial s) := by
  obtain ⟨span0, stack0, perm0, span2, stack2, perm2, f, x0, x1, x19⟩ := prologue own.whole P E s given.stack given.frame (initial s) rfl rfl rfl
  generalize initial s = t at span0 stack0 perm0 span2 stack2 perm2 f x0 x1 x19
  have loc : baseOf (path1.after3 image t).g (path1.after3 image t).sp 0 + BitVec.ofInt 64 (0) = s.regs.gpr[0] + BitVec.ofNat 64 0 := by
    change (path1.after3 image t).g[0] + BitVec.ofInt 64 0 = _
    rw [x0]; rfl
  have fit : 0 + 8 ≤ 16 * es.length + 8 := by omega
  have span4 := listSpan given.list given.bytes 0 fit (by decide)
  rw [← loc] at span4
  have g4 : ∀ d, (path1.after4 image t d).g = (path1.after3 image t).g.setIfInBounds 0 d := fun d =>
    congrArg (fun z => (path1.after3 image t).g.setIfInBounds 0 z) (Transfer.loadX _)
  have f4 : ∀ d, Framed own.whole s (path1.after4 image t d) := by
    intro d
    refine ⟨f.sp, fun j hj ge a b => ?_, f.mem, f.s29, f.s30, f.s19, f.s20⟩
    rw [g4]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact f.high j hj ge a b
  have x04 : ∀ d, (path1.after4 image t d).g[0] = d := by
    intro d; rw [g4]; simp
  by_cases empty : es = []
  · -- The list is only the terminator.
    have perm4 : ReadOK s (path1.after3 image t).V (s.regs.gpr[0] + BitVec.ofNat 64 0) 8 (0#64 : BitVec 64) := by
      have r := given.list.last
      rw [show es.length = 0 by simp [empty]] at r
      exact moveRead r fun j hj => f.mem _ (given.list.apart _ (listByte _ fit j hj)).1 (given.list.apart _ (listByte _ fit j hj)).2
    rw [← loc] at perm4
    have guard5 : cbzIsZero 1 0 (path1.after4 image t (0#64)).g = true := (CompareValue.cbzX _ 0 (by decide) (x04 _)).trans (by decide)
    have ep := epilogue own.whole P E s given.stack given.frame _ (f4 (0#64))
    rw [← same1] at span2 stack2 perm2
    rw [← same3] at span4 perm4
    rw [← same4] at guard5
    have p1 : SpanAt P ((path0.after18 image t (0#64)).sp + BitVec.ofInt 64 16) 16 8 := by rw [sp18]; exact ep.1
    have p2 : stackOK (path0.after18 image t (0#64)).sp 31 := by rw [sp18]; exact ep.2.1
    have p3 : ReadOK s (path0.after18 image t (0#64)).V ((path0.after18 image t (0#64)).sp + BitVec.ofInt 64 16) 16
        (IsaWitness.Release.Export.SvebM1b.pair16 s.regs.gpr[19] s.regs.gpr[20]) := by rw [sp18, V18]; exact ep.2.2.1
    have p4 : SpanAt P (path0.after14 image t (0#64) s.regs.gpr[19] s.regs.gpr[20]).sp 16 8 := by rw [sp14]; exact ep.2.2.2.1
    have p5 : stackOK (path0.after14 image t (0#64) s.regs.gpr[19] s.regs.gpr[20]).sp 31 := by rw [sp14]; exact ep.2.1
    have p6 : ReadOK s (path0.after14 image t (0#64) s.regs.gpr[19] s.regs.gpr[20]).V (path0.after14 image t (0#64) s.regs.gpr[19] s.regs.gpr[20]).sp 16
        (IsaWitness.Release.Export.SvebM1b.pair16 s.regs.gpr[29] s.regs.gpr[30]) := by rw [sp14, V14]; exact ep.2.2.2.2
    refine Rest.own (path0.body (img := image) l good det s P t (0#64) s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
      span0 stack0 perm0 span2 stack2 perm2 span4 perm4 guard5 p1 p2 p3 p4 p5 p6) ?_
    have hg := out0g t (0#64) s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    have hsp := out0sp t (0#64) s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    have hV := out0V t (0#64) s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    generalize path0.out image t (0#64) s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30] = o at hg hsp hV ⊢
    have res := restored s _ (f4 (0#64)) (path0.after17 image t (0#64)).g (0#64) (by rw [g17]; simp)
      (fun j hj ge => by rw [g17]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne])
    rw [← hg] at res
    refine fin _ _ ⟨res.1.trans (by rw [empty]; rfl), res.2.1, res.2.2, ?_, fun q far no => by rw [hV]; exact (f4 (0#64)).mem q far no⟩
    rw [hsp, (f4 (0#64)).sp]; exact BitVec.sub_add_cancel _ _
  · have pos : 0 < es.length := List.length_pos_iff.mpr empty
    have perm4 : ReadOK s (path1.after3 image t).V (s.regs.gpr[0] + BitVec.ofNat 64 0) 8 es[0].ptr :=
      moveRead (given.list.name 0 pos) fun j hj => f.mem _ (given.list.apart _ (listByte _ fit j hj)).1 (given.list.apart _ (listByte _ fit j hj)).2
    rw [← loc] at perm4
    have guard5 : cbzIsZero 1 0 (path1.after4 image t es[0].ptr).g = false :=
      (CompareValue.cbzX _ 0 (by decide) (x04 _)).trans (decide_eq_false (given.list.nonnull 0 pos))
    refine Rest.own (path1.body (img := image) l good det s P t es[0].ptr span0 stack0 perm0 span2 stack2 perm2 span4 perm4 guard5) ?_
    -- Instruction 6 keeps the name in x20, instruction 10 hands it to `strcmp`.
    have b1 : (path1.after4 image t es[0].ptr).g[1] = s.regs.gpr[1] := by
      rw [g4]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact x1
    have g6 : (path1.after6 image t es[0].ptr).g = (path1.after4 image t es[0].ptr).g.setIfInBounds 20 s.regs.gpr[1] :=
      congrArg (fun z => (path1.after4 image t es[0].ptr).g.setIfInBounds 20 z)
        ((show _ = (path1.after5 image t es[0].ptr).g[1] from Transfer.copyX _ 1 20 (by decide)).trans b1)
    have g10 : (path1.out image t es[0].ptr).g = ((path1.after4 image t es[0].ptr).g.setIfInBounds 20 s.regs.gpr[1]).setIfInBounds 1 s.regs.gpr[1] := by
      have a : (path1.out image t es[0].ptr).g = (path1.after6 image t es[0].ptr).g.setIfInBounds 1 s.regs.gpr[1] :=
        congrArg (fun z => (path1.after6 image t es[0].ptr).g.setIfInBounds 1 z)
          ((show _ = (path1.after7 image t es[0].ptr).g[20] from Transfer.copyX _ 20 1 (by decide)).trans
            (show (path1.after6 image t es[0].ptr).g[20] = _ by rw [g6]; simp))
      rw [a, g6]
    have inv : AtCall own.whole s es 0 pos (path1.out image t es[0].ptr) := by
      have base := f4 es[0].ptr
      refine ⟨⟨base.sp, fun j hj ge a b => ?_, base.mem, base.s29, base.s30, base.s19, base.s20⟩, ?_, ?_, ?_, ?_⟩
      · rw [g10]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact base.high j hj ge a b
      · rw [g10]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]; exact x04 _
      · rw [g10]; simp
      · rw [g10]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
        rw [g4]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
        rw [x19]; exact (BitVec.add_zero _).symm
      · rw [g10]; simp
    exact loop l good det given same assume atCall fin (es.length - 1) 0 pos _ _ (by omega) inv rfl

end CertiFFI.Card.Tests.SettingValue
end
