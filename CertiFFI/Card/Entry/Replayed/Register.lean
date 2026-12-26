/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
public import CertiFFI.Card.Entry.CallSafety.RetryPlan
/-! Instructions that only compute in registers: each may be cut off and started again, for any operands. Proved once here,
so no program needs a retry proof of its own. `CallSafety.RetryLookup` collects them. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Replayed
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open CertiFFI.Card.Walk CertiFFI.Card.Entry
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms OSWitness.Machine
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases bumps)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

theorem x64 (n : BitVec 5) (v : BitVec 64) (b : BitVec 2) (r : Regs) :
    AddSubShift.writeX64 n v (setBtype b r) = setBtype b (AddSubShift.writeX64 n v r) := by
  unfold AddSubShift.writeX64; split <;> rfl
theorem dst (S : Bool) (n : BitVec 5) (v : BitVec 64) (b : BitVec 2) (r : Regs) :
    AddSubImm.writeDst S n v (setBtype b r) = setBtype b (AddSubImm.writeDst S n v r) := by
  unfold AddSubImm.writeDst; (repeat' split) <;> rfl
theorem flagsIf (S : Bool) (z : BitVec 4) (b : BitVec 2) (r : Regs) :
    (if S = true then AddSubImm.setNZCV z (setBtype b r) else setBtype b r) =
      setBtype b (if S = true then AddSubImm.setNZCV z r else r) := by cases S <;> rfl
theorem gprIn (n : Nat) (h : n < 31) : Loc.gpr ⟨n, h⟩ ∈ replayWrites := by
  have all : ∀ i : Fin 31, Loc.gpr i ∈ replayWrites := by decide +kernel
  exact all ⟨n, h⟩
theorem nzcvIn : Loc.nzcv ∈ replayWrites := by decide +kernel
theorem spIn : Loc.field .SP_EL0 ∈ replayWrites := by decide +kernel
theorem fpX (n : BitVec 5) : ∀ l ∈ (if h : n.toNat < 31 then [Loc.gpr ⟨n.toNat, h⟩] else [] : Footprint), l ∈ replayWrites := by
  split
  · intro l hl; rw [List.mem_singleton] at hl; subst hl; exact gprIn _ _
  · intro l hl; cases hl
theorem fpDst (S : Bool) (n : BitVec 5) : ∀ l ∈ AddSubImm.dstFootprint S n, l ∈ replayWrites := by
  unfold AddSubImm.dstFootprint
  split
  · intro l hl; rw [List.mem_singleton] at hl; subst hl; exact gprIn _ _
  · split
    · intro l hl; cases hl
    · intro l hl; rw [List.mem_singleton] at hl; subst hl; exact spIn
theorem fpFlags (S : Bool) {fp : Footprint} (h : ∀ l ∈ fp, l ∈ replayWrites) :
    ∀ l ∈ (if S = true then [Loc.nzcv] else []) ++ fp, l ∈ replayWrites := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · cases S
    · cases hl
    · rw [ite_eq_left rfl, List.mem_singleton] at hl; subst hl; exact nzcvIn
  · exact h l hl

/-- A register update that does not look at BTYPE. -/
theorem upd {g : Regs → Regs} {fp : Footprint} (ok : ∀ l ∈ fp, l ∈ replayWrites)
    (free : ∀ b r, g (setBtype b r) = setBtype b (g r)) : Direct (.setRegs (fun _ => g) fp .done) :=
  .set ok (fun _ _ _ => rfl) (fun b _ r => free b r) .done
theorem bumpsD {p : Prog} (h : Direct p) : ∀ ks, Direct (bumps ks p)
  | [] => h
  | _ :: ks => .bump (bumpsD h ks)
theorem gprD (ks : List Nat) (n : BitVec 5) (v : Regs → BitVec 64) (hv : ∀ b r, v (setBtype b r) = v r) :
    Direct (GprResult.prog ks n v) := by
  refine bumpsD (upd ?_ ?_) ks
  · exact fpX n
  · intro b r
    change AddSubShift.writeX64 n (v (setBtype b r)) (setBtype b r) = _
    rw [hv, x64]; rfl

section Ready
variable {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop} {am mem : Memory} {ar r : Regs}

theorem guardedAny {real : Type} [Sail.SailReal real] {S : List Loc}
    (kit : Kit Rel Stop S replayWrites @okCall) {see : Int} {ks : List Nat} {F : Type}
    {E : ExecSpec F} {x : F} {reject : F → Bool} (ref : Unfaulted r) (act : Unfaulted ar)
    (h : ReadyAt Rel Stop R am (Register.SEE.set see ar) mem (Register.SEE.set see r) (E.prog x))
    {c : Case F} (hc : c ∈ IsaWitness.Forms.Impl.GuardedBtiStep.cases E reject see ks) :
    ReadyAt Rel Stop R am ar mem r (c.prog real x) := by
  cases hr : reject x with
  | false => exact ReadyAt.guarded kit ref act hr h hc
  | true =>
    refine ReadyAt.single kit ref act (see := see) (ks := ks)
      (q := .raise fun _ => .Error_Undefined ()) ?_ ReadyAt.fault
    simp only [IsaWitness.Forms.Impl.GuardedBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      exact ⟨false, by simp only [IsaWitness.Forms.Impl.GuardedBtiStep.formCase, hr, ↓reduceIte]; rfl⟩

variable (kit : Kit Rel Stop (openReads R) replayWrites @okCall)
include kit

theorem addSubImm (S op : Bool) (x : AddSubImm.Fields) : ReadyAt Rel Stop R am ar mem r (AddSubImm.execProg S op x) := by
  refine ReadyAt.directOpen kit (.bump (.bump (.bump (upd (fpFlags S (fpDst S x.Rd)) fun b r => ?_))))
  change AddSubImm.writeDst S x.Rd (AddSubImm.result S op x r).fst
    (if S = true then AddSubImm.setNZCV (AddSubImm.result S op x r).snd (setBtype b r) else setBtype b r) = _
  rw [flagsIf, dst]; rfl
theorem addSubShift (S op : Bool) (x : AddSubShift.Fields) : ReadyAt Rel Stop R am ar mem r (AddSubShift.execProg S op x) := by
  unfold AddSubShift.execProg; split
  · exact ReadyAt.fault
  refine ReadyAt.directOpen kit (.bump (.bump (.bump (upd (fpFlags S (fpX x.Rd)) fun b r => ?_))))
  change AddSubShift.writeX64 x.Rd (AddSubShift.result S op x r).fst
    (if S = true then AddSubImm.setNZCV (AddSubShift.result S op x r).snd (setBtype b r) else setBtype b r) = _
  rw [flagsIf, x64]; rfl
theorem logicalShift (op : LogicalOp) (i S : Bool) (x : LogicalShift.Operands) :
    ReadyAt Rel Stop R am ar mem r (LogicalShift.execProg op i S x) := by
  unfold LogicalShift.execProg; split
  · exact ReadyAt.fault
  refine ReadyAt.directOpen kit (bumpsD (upd (fpFlags S (fpX x.Rd)) fun b r => ?_) _)
  change AddSubShift.writeX64 x.Rd (LogicalShift.result op i x r).1
    (if S = true then AddSubImm.setNZCV (LogicalShift.result op i x r).2 (setBtype b r) else setBtype b r) = _
  rw [flagsIf, x64]; rfl
theorem carry (S sub : Bool) (x : AddSubCarry.Operands) : ReadyAt Rel Stop R am ar mem r (AddSubCarry.execProg S sub x) := by
  refine ReadyAt.directOpen kit (bumpsD (upd (fpFlags S (fpX x.Rd)) fun b r => ?_) _)
  change AddSubShift.writeX64 x.Rd (AddSubCarry.result sub x r).1
    (if S = true then AddSubImm.setNZCV (AddSubCarry.result sub x r).2 (setBtype b r) else setBtype b r) = _
  rw [flagsIf, x64]; rfl
theorem extend (S sub : Bool) (x : AddSubExtend.Operands) : ReadyAt Rel Stop R am ar mem r (AddSubExtend.execProg S sub x) := by
  unfold AddSubExtend.execProg; split
  · exact ReadyAt.fault
  rename_i good; clear good
  refine ReadyAt.directOpen kit (bumpsD (upd (fpFlags S (fpDst S x.Rd)) fun b r => ?_) _)
  change AddSubExtend.writeResult S sub x (setBtype b r) = setBtype b (AddSubExtend.writeResult S sub x r)
  rcases x with ⟨wide, ⟨⟨n, h⟩⟩, Rn, Rm, option, amount⟩
  change n < 32 at h
  cases S
  all_goals
    iterate 32
      cases n
      · rfl
      rename_i n
    omega
theorem logicalImm (op : LogicalOp) (S : Bool) (x : MaskImmediate.Fields) :
    ReadyAt Rel Stop R am ar mem r (LogicalImm.execProg op S x) := by
  unfold LogicalImm.execProg; split
  · exact ReadyAt.fault
  split
  · exact ReadyAt.fault
  refine ReadyAt.directOpen kit (.bump (upd (fpFlags S (fpDst S x.Rd)) fun b r => ?_))
  unfold LogicalImm.resultRegs
  dsimp only
  rw [flagsIf, dst]; rfl
theorem bitfield (e z : Bool) (x : MaskImmediate.Fields) : ReadyAt Rel Stop R am ar mem r (Bitfield.execProg e z x) := by
  unfold Bitfield.execProg; split
  · exact ReadyAt.fault
  split
  · exact ReadyAt.fault
  refine ReadyAt.directOpen kit (upd (fpX x.Rd) fun b r => ?_)
  unfold Bitfield.writeResult
  rw [x64]; rfl
theorem moveWide (op : MoveWideOp) (x : MoveWide.Fields) : ReadyAt Rel Stop R am ar mem r (MoveWide.execProg op x) := by
  unfold MoveWide.execProg; split
  · exact ReadyAt.fault
  refine ReadyAt.directOpen kit (.bump (upd (fpX x.Rd) fun b r => ?_))
  unfold MoveWide.writeResult
  rw [x64]; rfl
theorem multiply (op : Multiply.Operation) (x : Multiply.Operands) : ReadyAt Rel Stop R am ar mem r (Multiply.execProg op x) := by
  refine ReadyAt.directOpen kit (bumpsD (upd (fpX x.Rd) fun b r => ?_) _)
  unfold Multiply.writeResult
  rw [x64]; rfl
theorem gprResult (ks : List Nat) (n : BitVec 5) (v : Regs → BitVec 64) (hv : ∀ b r, v (setBtype b r) = v r) :
    ReadyAt Rel Stop R am ar mem r (GprResult.prog ks n v) := ReadyAt.directOpen kit (gprD ks n v hv)
theorem extract (x : Extract.Operands) : ReadyAt Rel Stop R am ar mem r (Extract.execProg x) := by
  unfold Extract.execProg; split
  · exact ReadyAt.fault
  exact gprResult kit _ _ _ fun _ _ => rfl
theorem byteRev (x : Reversal.Byte.Operands) : ReadyAt Rel Stop R am ar mem r (Reversal.Byte.execProg x) := by
  unfold Reversal.Byte.execProg; split
  · exact ReadyAt.fault
  rename_i shape _
  exact gprResult kit _ _ _ fun _ _ => by cases shape <;> rfl
end Ready

macro "free_row " d:ident x:ident " by " t:term : tactic => `(tactic| (
  intro E P p rec
  refine ⟨rec.plain, .inl (rec.nr.ordinary (by intro e; cases e)), .inr ?_⟩
  intro m a rel stop R ok h _
  have st : Static regLimits $d := Limits.ofTest (by decide +kernel)
  refine ⟨_, $d, regLimits, $x, rfl, st, rfl, by decide +kernel, by decide +kernel, ?_⟩
  intro c hc
  have small := h.kit.restrict (S := openReads ($d).reads) fun l hl => h.reads (openReads_mono st.reads hl)
  first
    | exact ReadyAt.atCases small h.ref h.act (x := $x) ($t small) hc
    | exact guardedAny small h.ref h.act (x := $x) ($t small) hc
    | exact readyAtReal small h.ref h.act (x := $x) ($t small) hc))
theorem addImm (x : AddSubImm.Fields) {d : Nat} : Replayable (.addImm x) d := by free_row AddSubImm.Add.data x by (addSubImm · _ _ _)
theorem addsImm (x : AddSubImm.Fields) {d : Nat} : Replayable (.addsImm x) d := by free_row AddSubImm.Adds.data x by (addSubImm · _ _ _)
theorem subImm (x : AddSubImm.Fields) {d : Nat} : Replayable (.subImm x) d := by free_row AddSubImm.Sub.data x by (addSubImm · _ _ _)
theorem subsImm (x : AddSubImm.Fields) {d : Nat} : Replayable (.subsImm x) d := by free_row AddSubImm.Subs.data x by (addSubImm · _ _ _)
theorem addShift (x : AddSubShift.Fields) {d : Nat} : Replayable (.addShift x) d := by free_row AddSubShift.Add.data x by (addSubShift · _ _ _)
theorem addsShift (x : AddSubShift.Fields) {d : Nat} : Replayable (.addsShift x) d := by free_row AddSubShift.Adds.data x by (addSubShift · _ _ _)
theorem subShift (x : AddSubShift.Fields) {d : Nat} : Replayable (.subShift x) d := by free_row AddSubShift.Sub.data x by (addSubShift · _ _ _)
theorem subsShift (x : AddSubShift.Fields) {d : Nat} : Replayable (.subsShift x) d := by free_row AddSubShift.Subs.data x by (addSubShift · _ _ _)
theorem movz (x : MoveWide.Fields) {d : Nat} : Replayable (.movz x) d := by free_row MoveWide.Movz.data x by (moveWide · _ _)
theorem movn (x : MoveWide.Fields) {d : Nat} : Replayable (.movn x) d := by free_row MoveWide.Movn.data x by (moveWide · _ _)
theorem movk (x : MoveWide.Fields) {d : Nat} : Replayable (.movk x) d := by free_row MoveWide.Movk.data x by (moveWide · _ _)
theorem orn (x : LogicalShift.Orn.Fields) {d : Nat} : Replayable (.orn x) d := by free_row LogicalShift.Orn.data x by (logicalShift · _ _ _ _)
theorem bic (x : LogicalShift.Bic.Fields) {d : Nat} : Replayable (.bic x) d := by free_row LogicalShift.Bic.data x by (logicalShift · _ _ _ _)
theorem andShift (x : LogicalShift.And.Fields) {d : Nat} : Replayable (.andShift x) d := by free_row LogicalShift.And.data x by (logicalShift · _ _ _ _)
theorem orr (x : LogicalShift.Orr.Fields) {d : Nat} : Replayable (.orr x) d := by free_row LogicalShift.Orr.data x by (logicalShift · _ _ _ _)
theorem eorShift (x : LogicalShift.Eor.Fields) {d : Nat} : Replayable (.eorShift x) d := by free_row LogicalShift.Eor.data x by (logicalShift · _ _ _ _)
theorem andsShift (x : LogicalShift.Ands.Fields) {d : Nat} : Replayable (.andsShift x) d := by free_row LogicalShift.Ands.data x by (logicalShift · _ _ _ _)
theorem bicsShift (x : LogicalShift.Bics.Fields) {d : Nat} : Replayable (.bicsShift x) d := by free_row LogicalShift.Bics.data x by (logicalShift · _ _ _ _)
theorem andImm (x : MaskImmediate.Fields) {d : Nat} : Replayable (.andImm x) d := by free_row LogicalImm.And.data x by (logicalImm · _ _ _)
theorem andsImm (x : MaskImmediate.Fields) {d : Nat} : Replayable (.andsImm x) d := by free_row LogicalImm.Ands.data x by (logicalImm · _ _ _)
theorem orrImm (x : MaskImmediate.Fields) {d : Nat} : Replayable (.orrImm x) d := by free_row LogicalImm.Orr.data x by (logicalImm · _ _ _)
theorem eorImm (x : MaskImmediate.Fields) {d : Nat} : Replayable (.eorImm x) d := by free_row LogicalImm.Eor.data x by (logicalImm · _ _ _)
theorem ubfm (x : MaskImmediate.Fields) {d : Nat} : Replayable (.ubfm x) d := by free_row Bitfield.Ubfm.data x by (bitfield · _ _ _)
theorem sbfm (x : MaskImmediate.Fields) {d : Nat} : Replayable (.sbfm x) d := by free_row Bitfield.Sbfm.data x by (bitfield · _ _ _)
theorem bfm (x : MaskImmediate.Fields) {d : Nat} : Replayable (.bfm x) d := by free_row Bitfield.Bfm.data x by (bitfield · _ _ _)
theorem adc (x : AddSubCarry.Adc.Fields) {d : Nat} : Replayable (.adc x) d := by free_row AddSubCarry.Adc.data x by (carry · _ _ _)
theorem adcs (x : AddSubCarry.Adcs.Fields) {d : Nat} : Replayable (.adcs x) d := by free_row AddSubCarry.Adcs.data x by (carry · _ _ _)
theorem sbc (x : AddSubCarry.Sbc.Fields) {d : Nat} : Replayable (.sbc x) d := by free_row AddSubCarry.Sbc.data x by (carry · _ _ _)
theorem sbcs (x : AddSubCarry.Sbcs.Fields) {d : Nat} : Replayable (.sbcs x) d := by free_row AddSubCarry.Sbcs.data x by (carry · _ _ _)
theorem madd (x : Multiply.Madd.Fields) {d : Nat} : Replayable (.madd x) d := by free_row Multiply.Madd.data x by (multiply · _ _)
theorem msub (x : Multiply.Msub.Fields) {d : Nat} : Replayable (.msub x) d := by free_row Multiply.Msub.data x by (multiply · _ _)
theorem umaddl (x : Multiply.Umaddl.Fields) {d : Nat} : Replayable (.umaddl x) d := by free_row Multiply.Umaddl.data x by (multiply · _ _)
theorem smaddl (x : Multiply.Smaddl.Fields) {d : Nat} : Replayable (.smaddl x) d := by free_row Multiply.Smaddl.data x by (multiply · _ _)
theorem umulh (x : Multiply.Umulh.Fields) {d : Nat} : Replayable (.umulh x) d := by free_row Multiply.Umulh.data x by (multiply · _ _)
theorem lslv (x : VariableShift.Lslv.Fields) {d : Nat} : Replayable (.lslv x) d := by free_row VariableShift.Lslv.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem lsrv (x : VariableShift.Lsrv.Fields) {d : Nat} : Replayable (.lsrv x) d := by free_row VariableShift.Lsrv.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem asrv (x : VariableShift.Asrv.Fields) {d : Nat} : Replayable (.asrv x) d := by free_row VariableShift.Asrv.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem rorv (x : VariableShift.Rorv.Fields) {d : Nat} : Replayable (.rorv x) d := by free_row VariableShift.Rorv.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem addExtend (x : AddSubExtend.Add.Fields) {d : Nat} : Replayable (.addExtend x) d := by free_row AddSubExtend.Add.data x by (extend · _ _ _)
theorem addsExtend (x : AddSubExtend.Adds.Fields) {d : Nat} : Replayable (.addsExtend x) d := by free_row AddSubExtend.Adds.data x by (extend · _ _ _)
theorem subsExtend (x : AddSubExtend.Subs.Fields) {d : Nat} : Replayable (.subsExtend x) d := by free_row AddSubExtend.Subs.data x by (extend · _ _ _)
theorem extr (x : Extract.Extr.Fields) {d : Nat} : Replayable (.extr x) d := by free_row Extract.Extr.data x by (extract · _)
theorem rev (x : Reversal.Rev.Fields) {d : Nat} : Replayable (.rev x) d := by free_row Reversal.Rev.data x by (byteRev · _)
theorem rbit (x : Reversal.Rbit.Fields) {d : Nat} : Replayable (.rbit x) d := by free_row Reversal.Rbit.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem rev16 (x : Reversal.Rev16.Fields) {d : Nat} : Replayable (.rev16 x) d := by free_row Reversal.Rev16.data x by (byteRev · _)
theorem adr (x : AddressRelative.Adr.Fields) {d : Nat} : Replayable (.adr x) d := by free_row AddressRelative.Adr.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem adrp (x : AddressRelative.Adrp.Fields) {d : Nat} : Replayable (.adrp x) d := by free_row AddressRelative.Adrp.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem subExtend (x : AddSubExtend.Sub.Fields) {d : Nat} : Replayable (.subExtend x) d := by free_row AddSubExtend.Sub.data x by (extend · _ _ _)
theorem smulh (x : Multiply.Smulh.Fields) {d : Nat} : Replayable (.smulh x) d := by free_row Multiply.Smulh.data x by (multiply · _ _)
theorem eonShift (x : LogicalShift.Eon.Fields) {d : Nat} : Replayable (.eonShift x) d := by free_row LogicalShift.Eon.data x by (logicalShift · _ _ _ _)
theorem udiv (x : Divide.Udiv.Fields) {d : Nat} : Replayable (.udiv x) d := by free_row Divide.Udiv.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem sdiv (x : Divide.Sdiv.Fields) {d : Nat} : Replayable (.sdiv x) d := by free_row Divide.Sdiv.data x by (gprResult · _ _ _ fun _ _ => rfl)
theorem clz (x : LeadingCount.Clz.Fields) {d : Nat} : Replayable (.clz x) d := by free_row LeadingCount.Clz.data x by (gprResult · _ _ _ fun _ _ => rfl)
end CertiFFI.Card.Entry.Replayed
end
