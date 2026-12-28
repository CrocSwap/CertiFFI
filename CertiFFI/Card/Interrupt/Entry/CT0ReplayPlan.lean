/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Interrupt.IdleSample
public import CertiFFI.Card.Interrupt.IndexedAddress
public import CertiFFI.Card.Interrupt.Entry.IndexedSites
public import CertiFFI.Card.Interrupt.Entry.RegisterSites
public import CertiFFI.Card.Interrupt.Entry.RecordedReplay
public import CertiFFI.Card.Interrupt.Entry.StorePreRow

/-! Closed instruction dispatch for the retirement pilot. Read permissions
and clean spans come from the very step that is being replayed. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open IsaWitness.Release.Export.Interrupt.Entry (alignedStack)
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false

def Replayable (op : Listing.Op) (d : Nat := 8) :=
  ∀ {E : Env} {P : VA → Prop} {p : RunStep}, Retired E P p op d →
    OrdinaryRow P p op.encode

open IsaWitness.Forms.Impl.Forms.Conditional in
/-- No conditional instruction looks at BTYPE. Proved once with variable operands: on a concrete
word the kernel would compute the flags of both register files. -/
theorem conditionalBlind (op : Operation) (x : Operands) : BtypeFree (execProg op x) := by
  have sample (t : Bool) : BtypeFree (sampleProg t) := by cases t <;> btype_program
  have gpr (b : BitVec 2) (r : ArmFull.Regs) (n : BitVec 5) :
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 n (setBtype b r) =
        IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 n r := rfl
  have gpr32 (b : BitVec 2) (r : ArmFull.Regs) (n : BitVec 5) :
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd32 n (setBtype b r) =
        IsaWitness.Forms.Impl.Forms.AddSubShift.rd32 n r := rfl
  have branch (t : Bool) : BtypeFree (branchProg op t x) := by
    refine .setRegs (fun _ _ _ => rfl) (fun b _ r => ?_) ?_ (sample t)
    · cases op with
      | select i v =>
        have e : selectValue i v t x (setBtype b r) = selectValue i v t x r := by
          simp only [selectValue,gpr,gpr32]
        simp only [update,e]
        unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
        split <;> rfl
      | compareReg u =>
        have e : compareValue false u t x (setBtype b r) = compareValue false u t x r := by
          simp only [compareValue,gpr,gpr32]
        simp only [update,e]; rfl
      | compareImm u =>
        have e : compareValue true u t x (setBtype b r) = compareValue true u t x r := by
          simp only [compareValue,gpr,gpr32]
        simp only [update,e]; rfl
    · cases op <;> simp only [footprint]
      · split <;> simp
      all_goals simp
  cases op <;>
    exact .bump (by first | exact .test (fun _ _ => rfl) (branch true) (branch false)
                          | exact .bump (.test (fun _ _ => rfl) (branch true) (branch false)))

/-- Ordinary plans check the original form-wide condition at each
concrete word, independently of visit-specific retry evidence. -/
theorem Replayable.ofWord {op : Listing.Op} {d : Nat}
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true)
    (route : ∀ {E : Env} {P : VA → Prop} {p : RunStep}, Retired E P p op d →
      BranchWord op.encode ∨ SiteProof P p op.encode) : Replayable op d :=
  fun r => ⟨r.plain, .inl nr, route r⟩

/-- The hint form lists the user system call. HINT #0 never makes it. -/
def nopLimits : CertiFFI.Card.Interrupt.Limits :=
  ⟨decoderReads,[.branchTargetException,.userSys],[]⟩

open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay IsaWitness.Forms.Impl.Forms in
theorem nopReplayable {d : Nat} : Replayable .nop d := by
  intro E P p r
  refine ⟨r.plain,.inr rfl,.inr ?_⟩
  intro m a rel stop R ok h _
  have st : Static nopLimits System.Hint.data := Limits.ofTest (by decide +kernel)
  refine ⟨_,System.Hint.data,nopLimits,⟨0#4,0#3,by decide +kernel⟩,rfl,st,rfl,
    by decide +kernel,by decide +kernel,?_⟩
  intro c hc
  have kit := h.kit.restrict (S := openReads System.Hint.data.reads)
    fun l hl => h.reads (openReads_mono st.reads hl)
  refine ReadyAt.single kit h.ref h.act (see := System.Hint.form.seeIndex) (ks := [4018]) ?_
    (.directOpen kit Direct.done)
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨false,rfl⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ⟨true,rfl⟩
  cases hc

def Prefix (l : Listing.Text) (n : Nat) (align : Nat → Nat := fun _ => 8) :=
  ∀ k < n, Replayable (l.op k) (align k)

theorem empty (l : Listing.Text) (align : Nat → Nat) : Prefix l 0 align := fun k h => False.elim (Nat.not_lt_zero k h)

theorem snoc {l : Listing.Text} {n : Nat}
    {align : Nat → Nat} (last : Replayable (l.op n) (align n))
    (prev : Prefix l n align) : Prefix l (n+1) align := by
  intro k hk
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
  · exact last
  exact prev k lt

end CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
end

public meta section
namespace CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open IsaWitness.Release.Export.Interrupt.Entry (alignedStack)
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Decode CertiFFI.Card.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Forms.Impl.Forms.Conditional
open Lean Meta Elab Tactic

/-- Byte, halfword, sign-extending and unscaled accesses. The address is base plus immediate. -/
macro "offset_row" : tactic =>
  `(tactic| (
    intro E P p recd
    right
    intro m a rel stop R ok h _
    have valid := (show CertiFFI.Card.Entry.Access.Valid E P p _ _ from recd.access)
    have span := valid.span
    memory_site h, span, (show CertiFFI.Card.Entry.Access.Read _ _ _ from valid.permission).clean
    all_goals first
      | exact alignedStack (valid.stack rfl)
      | change CertiFFI.Card.Walk.OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ + _ = _
        rw [h.gpr,h.sp]
        <;> rfl
      | change CertiFFI.Card.Walk.OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ = _
        rw [h.gpr,h.sp]
        <;> exact (BitVec.add_zero _).symm))

/-- Register offsets. The index register is read from the same pre-state as the base. -/
macro "indexed_row" : tactic =>
  `(tactic| (
    intro E P p recd
    right
    intro m a rel stop R ok h _
    have valid := (show CertiFFI.Card.Entry.Access.Valid E P p _ _ from recd.access)
    have span := valid.span
    memory_site h, span, (show CertiFFI.Card.Entry.Access.Read _ _ _ from valid.permission).clean
    all_goals first
      | exact alignedStack (valid.stack rfl)
      | exact indexedAddress h.gpr h.sp
      | exact indexedAddressPlain h.gpr h.sp))

elab "replay_row" : tactic => withMainContext do
  let_expr Replayable op _ := (← getMainTarget) | throwError "expected Replayable"
  let tag := (← withTransparency .all (whnf op)).getAppFn.constName?.getD .anonymous
  if tag == ``Listing.Op.nop then
    evalTactic (← `(tactic| exact nopReplayable))
    return
  evalTactic (← `(tactic| refine Replayable.ofWord (by decide +kernel) ?_))
  match tag with
  | ``Listing.Op.csinc | ``Listing.Op.csel | ``Listing.Op.csinv | ``Listing.Op.csneg
  | ``Listing.Op.ccmpReg | ``Listing.Op.ccmpImm | ``Listing.Op.ccmnImm =>
    let (root,operation) ← match tag with
      | ``Listing.Op.csel => pure (``Csel.data,← `(term| .select false false))
      | ``Listing.Op.csinc => pure (``Csinc.data,← `(term| .select true false))
      | ``Listing.Op.csinv => pure (``Csinv.data,← `(term| .select false true))
      | ``Listing.Op.csneg => pure (``Csneg.data,← `(term| .select true true))
      | ``Listing.Op.ccmpReg => pure (``CcmpReg.data,← `(term| .compareReg true))
      | ``Listing.Op.ccmpImm => pure (``CcmpImm.data,← `(term| .compareImm true))
      | _ => pure (``CcmnImm.data,← `(term| .compareImm false))
    let data := mkIdent root
    let ty := mkIdent (root.getPrefix.str "Fields")
    let form := mkIdent (root.getPrefix.str "form")
    let operands := mkIdent (root.getPrefix.str "operands")
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| (
      intro E P p _
      right
      intro m a rel stop R ok h idle
      have st : Static regLimits $data := Limits.ofTest (by decide +kernel)
      refine ⟨_,$data,regLimits,($x : $ty),rfl,st,rfl,
        by decide +kernel,by decide +kernel,?_⟩
      intro c hc
      have kit := h.kit.restrict (S := openReads ($data).reads)
        fun l hl => h.reads (openReads_mono st.reads hl)
      refine ReadyAt.single kit h.ref h.act (see := ($form).seeIndex) (ks := [])
        (q := execProg $operation ($operands $x)) ?_ ?_
      · cases hc with
        | head => exact ⟨false,rfl⟩
        | tail _ rest =>
          cases rest with
          | head => exact ⟨true,rfl⟩
          | tail _ more => cases more
      refine ReadyAt.opened (conditionalBlind _ _) ?_
      apply ReadyAt.bumpsOf kit
      apply ReadyAt.test kit
      all_goals apply ReadyAt.idleSample kit
      all_goals first | decide +kernel | exact idle)))
  | ``Listing.Op.cbz => evalTactic (← `(tactic| exact fun _ => .inl (.compare (by decide +kernel))))
  | ``Listing.Op.cbnz => evalTactic (← `(tactic| exact fun _ => .inl (.compareNonzero (by decide +kernel))))
  | ``Listing.Op.tbz => evalTactic (← `(tactic| exact fun _ => .inl (.bitZero (by decide +kernel))))
  | ``Listing.Op.tbnz => evalTactic (← `(tactic| exact fun _ => .inl (.bitNonzero (by decide +kernel))))
  | ``Listing.Op.jump => evalTactic (← `(tactic| exact fun _ => .inl (.jump (by decide +kernel))))
  | ``Listing.Op.bl => evalTactic (← `(tactic| exact fun _ => .inl (.link (by decide +kernel))))
  | ``Listing.Op.ret => evalTactic (← `(tactic| exact fun _ => .inl (.ret (by decide +kernel))))
  | ``Listing.Op.condBranch => evalTactic (← `(tactic| exact fun _ => .inl (.cond (by decide +kernel))))
  | ``Listing.Op.stpPre => evalTactic (← `(tactic| (intro E P p recd; right; stp_pre_site recd)))
  | ``Listing.Op.ldpPre => evalTactic (← `(tactic| (intro E P p recd; right; ldp_pre_site recd)))
  | ``Listing.Op.ldpPost => evalTactic (← `(tactic| (intro E P p recd; right; ldp_post_site recd)))
  | ``Listing.Op.ldp | ``Listing.Op.stp | ``Listing.Op.ldrU | ``Listing.Op.strU
  | ``Listing.Op.ldrPost | ``Listing.Op.strPost | ``Listing.Op.ldur | ``Listing.Op.stpPost
  | ``Listing.Op.ldrbU | ``Listing.Op.strbU | ``Listing.Op.ldrbPost | ``Listing.Op.strbPost =>
    evalTactic (← `(tactic| (
      intro E P p recd
      right
      intro m a rel stop R ok h _
      have valid := (show CertiFFI.Card.Entry.Access.Valid E P p _ _ from recd.access)
      have span := valid.span
      memory_site h, span, (show CertiFFI.Card.Entry.Access.Read _ _ _ from valid.permission).clean
      all_goals first
        | exact alignedStack (valid.stack rfl)
        | change CertiFFI.Card.Walk.OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ + _ = _
          rw [h.gpr,h.sp]
          <;> rfl
        | try simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]
          change CertiFFI.Card.Walk.OpStep.baseOf m.regs.gpr m.regs.SP_EL0 _ = _
          rw [h.gpr,h.sp]
          <;> exact (BitVec.add_zero _).symm)))
  | ``Listing.Op.ldrhU | ``Listing.Op.strhU | ``Listing.Op.ldrhPost | ``Listing.Op.ldrsbU
  | ``Listing.Op.ldrshU | ``Listing.Op.ldrswU | ``Listing.Op.ldursb | ``Listing.Op.ldursh
  | ``Listing.Op.ldursw | ``Listing.Op.ldurb | ``Listing.Op.ldurh | ``Listing.Op.stur | ``Listing.Op.sturb
  | ``Listing.Op.sturh | ``Listing.Op.strhPost =>
    evalTactic (← `(tactic| offset_row))
  | ``Listing.Op.strPre =>
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| str_pre_row IsaWitness.Forms.Impl.Forms.LoadStore.StrImmPre [4522,4523,4524] $x))
  | ``Listing.Op.strbPre =>
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| str_pre_row IsaWitness.Forms.Impl.Forms.LoadStore.StrbImmPre [4531,4532,4533] $x))
  | ``Listing.Op.strhPre =>
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| str_pre_row IsaWitness.Forms.Impl.Forms.LoadStore.StrhImmPre [4540,4541,4542] $x))
  | ``Listing.Op.ldrPre =>
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| ldr_pre_row IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmPre [4468,4469,4470] $x))
  | ``Listing.Op.ldrbPre =>
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| ldr_pre_row IsaWitness.Forms.Impl.Forms.LoadStore.LdrbImmPre [4477,4478,4479] $x))
  | ``Listing.Op.ldrhPre =>
    let x ← PrettyPrinter.delab (← withTransparency .all (whnf op)).appArg!
    evalTactic (← `(tactic| ldr_pre_row IsaWitness.Forms.Impl.Forms.LoadStore.LdrhImmPre [4486,4487,4488] $x))
  | ``Listing.Op.ldrReg | ``Listing.Op.strReg | ``Listing.Op.ldrbReg | ``Listing.Op.strbReg
  | ``Listing.Op.ldrhReg | ``Listing.Op.strhReg | ``Listing.Op.ldrsbReg | ``Listing.Op.ldrshReg
  | ``Listing.Op.ldrswReg => evalTactic (← `(tactic| indexed_row))
  | _ =>
    evalTactic (← `(tactic| (
      intro E P p _
      right
      intro m a rel stop R ok h _
      have kit := h.kit
      have sub := h.reads
      have ref := h.ref
      have act := h.act
      register_site kit, sub, ref, act)))

elab "replay_prefix" : tactic => withMainContext do
  let_expr Prefix _ count _ := (← getMainTarget) | throwError "expected Prefix"
  let n ← closedNat count
  for i in [:n] do
    let k := Syntax.mkNumLit (toString (n - 1 - i))
    evalTactic (← `(tactic| (refine snoc (n := $k) ?_ ?_; focus replay_row)))
  evalTactic (← `(tactic| exact empty _ _))

end CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
end
