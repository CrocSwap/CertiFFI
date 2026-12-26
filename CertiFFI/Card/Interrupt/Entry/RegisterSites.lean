/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Interrupt.Direct
public import CertiFFI.Card.Walk.Decode
public import CertiFFI.Card.Interrupt.Entry.ReadInventory

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt
def regLimits : Limits := ⟨decoderReads,[.branchTargetException],[]⟩

open CertiFFI.Card.Interrupt.Replay IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl in
/-- The twin of `ReadyAt.atCases` for a form whose value uses the model's real numbers (`UDIV`, `SDIV`). -/
theorem readyAtReal {Rel : State → State → Prop} {Stop : State → State → State → exception → State → Prop}
    {R S : List Loc} {okCall : {α : Type} → State → Call α → Prop} {am mem : Memory} {ar r : Regs}
    {real : Type} [Sail.SailReal real] (kit : Kit Rel Stop S replayWrites @okCall)
    {see : Int} {ks : List Nat} {F : Type} {E : RealBtiStep.ExecSpec F} {x : F}
    (ref : CertiFFI.Card.Walk.Unfaulted r) (act : CertiFFI.Card.Walk.Unfaulted ar)
    (h : ReadyAt Rel Stop R am (Register.SEE.set see ar) mem (Register.SEE.set see r) (E.prog real x))
    {c : Case F} (hc : c ∈ RealBtiStep.cases E see ks) : ReadyAt Rel Stop R am ar mem r (c.prog real x) := by
  have base {c : Case F} (hc : c ∈ BtiStep.cases (E.forCarrier real) see ks) :=
    ReadyAt.atCases (real := real) kit (E := E.forCarrier real) ref act h hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact base (c := BtiStep.caseOff (E.forCarrier real) see ks) List.mem_cons_self
  rcases List.mem_cons.1 hc with rfl | hc
  · exact base (c := BtiStep.caseOn (E.forCarrier real) see ks) (List.mem_cons_of_mem _ List.mem_cons_self)
  · cases hc
end CertiFFI.Card.Interrupt.Entry
end

public meta section
namespace CertiFFI.Card.Interrupt.Entry
open Lean Meta Elab Tactic
open CertiFFI.Card.Walk.Decode CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
set_option autoImplicit false

private def operands (w : Nat) : TacticM (Name × List (Nat × Nat) × Bool) := do
  let shift := [(31,1),(22,2),(16,5),(10,6),(5,5),(0,5)]
  let imm := [(31,1),(0,5),(5,5),(10,12),(22,1)]
  let mask := [(31,1),(22,1),(16,6),(10,6),(5,5),(0,5)]
  let wide := [(31,1),(21,2),(5,16),(0,5)]
  let carry := [(31,1),(16,5),(5,5),(0,5)]
  match w &&& 0x7fe0fc00 with
  | 0x1a000000 => return (`AddSubCarry.Adc,carry,false)
  | 0x3a000000 => return (`AddSubCarry.Adcs,carry,false)
  | 0x5a000000 => return (`AddSubCarry.Sbc,carry,false)
  | 0x7a000000 => return (`AddSubCarry.Sbcs,carry,false)
  | 0x1ac00800 => return (`Divide.Udiv,carry,false)
  | 0x1ac00c00 => return (`Divide.Sdiv,carry,false)
  | 0x1ac02000 => return (`VariableShift.Lslv,carry,false)
  | 0x1ac02400 => return (`VariableShift.Lsrv,carry,false)
  | 0x1ac02800 => return (`VariableShift.Asrv,carry,false)
  | 0x1ac02c00 => return (`VariableShift.Rorv,carry,false)
  | _ => pure ()
  if w &&& 0x7fe08000 == 0x1b000000 then
    return (`Multiply.Madd,[(31,1),(16,5),(10,5),(5,5),(0,5)],false)
  if w &&& 0x7fe08000 == 0x1b008000 then
    return (`Multiply.Msub,[(31,1),(16,5),(10,5),(5,5),(0,5)],false)
  if w &&& 0xffe08000 == 0x9ba00000 then
    return (`Multiply.Umaddl,[(16,5),(10,5),(5,5),(0,5)],false)
  if w &&& 0xffe08000 == 0x9b200000 then
    return (`Multiply.Smaddl,[(16,5),(10,5),(5,5),(0,5)],false)
  if w &&& 0xffe0fc00 == 0x9bc07c00 then
    return (`Multiply.Umulh,[(16,5),(5,5),(0,5)],false)
  if w &&& 0xffe0fc00 == 0x9b407c00 then
    return (`Multiply.Smulh,[(16,5),(5,5),(0,5)],false)
  if w &&& 0x7fa00000 == 0x13800000 then
    return (`Extract.Extr,[(31,1),(22,1),(16,5),(10,6),(5,5),(0,5)],false)
  if w &&& 0x7ffffc00 == 0x5ac00000 then
    return (`Reversal.Rbit,[(31,1),(5,5),(0,5)],false)
  if w &&& 0x7ffffc00 == 0x5ac00400 then
    return (`Reversal.Rev16,[(31,1),(5,5),(0,5)],false)
  if w &&& 0x7ffffc00 == 0x5ac01000 then
    return (`LeadingCount.Clz,[(31,1),(5,5),(0,5)],false)
  if w &&& 0x7ffff800 == 0x5ac00800 then
    return (`Reversal.Rev,[(31,1),(10,1),(5,5),(0,5)],false)
  let extend := [(31,1),(16,5),(13,3),(10,3),(5,5),(0,5)]
  match w &&& 0x7fe00000 with
  | 0x0b200000 => return (`AddSubExtend.Add,extend,false)
  | 0x2b200000 => return (`AddSubExtend.Adds,extend,false)
  | 0x4b200000 => return (`AddSubExtend.Sub,extend,false)
  | 0x6b200000 => return (`AddSubExtend.Subs,extend,false)
  | _ => pure ()
  match w &&& 0x7f800000 with
  | 0x11000000 => return (`AddSubImm.Add,imm,false)
  | 0x31000000 => return (`AddSubImm.Adds,imm,false)
  | 0x51000000 => return (`AddSubImm.Sub,imm,false)
  | 0x71000000 => return (`AddSubImm.Subs,imm,false)
  | 0x12000000 => return (`LogicalImm.And,mask,true)
  | 0x32000000 => return (`LogicalImm.Orr,mask,true)
  | 0x52000000 => return (`LogicalImm.Eor,mask,true)
  | 0x33000000 => return (`Bitfield.Bfm,mask,true)
  | 0x72000000 => return (`LogicalImm.Ands,mask,true)
  | 0x53000000 => return (`Bitfield.Ubfm,mask,true)
  | 0x13000000 => return (`Bitfield.Sbfm,mask,true)
  | 0x52800000 => return (`MoveWide.Movz,wide,false)
  | 0x12800000 => return (`MoveWide.Movn,wide,false)
  | 0x72800000 => return (`MoveWide.Movk,wide,false)
  | _ =>
    if w &&& 0x9f000000 == 0x90000000 then
      return (`AddressRelative.Adrp,[(29,2),(5,19),(0,5)],false)
    if w &&& 0x9f000000 == 0x10000000 then
      return (`AddressRelative.Adr,[(29,2),(5,19),(0,5)],false)
    let name ← match w &&& 0x7f200000 with
      | 0x0b000000 => pure `AddSubShift.Add
      | 0x2b000000 => pure `AddSubShift.Adds
      | 0x4b000000 => pure `AddSubShift.Sub
      | 0x6b000000 => pure `AddSubShift.Subs
      | 0x0a000000 => pure `LogicalShift.And
      | 0x6a000000 => pure `LogicalShift.Ands
      | 0x0a200000 => pure `LogicalShift.Bic
      | 0x6a200000 => pure `LogicalShift.Bics
      | 0x4a000000 => pure `LogicalShift.Eor
      | 0x4a200000 => pure `LogicalShift.Eon
      | 0x2a000000 => pure `LogicalShift.Orr
      | 0x2a200000 => pure `LogicalShift.Orn
      | _ => throwError "unsupported register instruction"
    return (name,shift,false)

/-- Select an integer decoder and check its closed operands, both case programs
and every write. The result is over arbitrary decoder inputs without a branch-target fault. Their BTYPE may differ. -/
elab "register_site " kit:ident ", " sub:ident ", " ref:ident ", " act:ident : tactic => withMainContext do
  let_expr SiteAt _ _ _ _ _ _ _ _ word := (← getMainTarget) | throwError "expected a replay SiteAt"
  let w ← closedNat (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) word)
  let (name,layout,guarded) ← operands w
  let root := `IsaWitness.Forms.Impl.Forms ++ name
  let ty := mkIdent ((match name.getPrefix with
    | `LogicalImm | `Bitfield => `IsaWitness.Forms.Impl.Forms.MaskImmediate
    | `AddSubImm | `AddSubShift | `MoveWide => root.getPrefix
    | _ => root).str "Fields")
  let data := mkIdent (root.str "data")
  let args ← fields w layout
  let x ← `(term| ($args : $ty))
  let step ← if guarded then
      `(tactic| (
        apply ReadyAt.guarded small $ref $act (by decide +kernel) _ hc (x := $x)
        simp only [IsaWitness.Forms.Impl.Forms.Bitfield.execSpec,
          IsaWitness.Forms.Impl.Forms.LogicalImm.execSpec,
          IsaWitness.Forms.Impl.Forms.Bitfield.execProg,
          IsaWitness.Forms.Impl.Forms.LogicalImm.execProg]
        split
        · exact ReadyAt.fault
        split
        · exact ReadyAt.fault
        apply ReadyAt.directOpen small))
    else if name.getPrefix == `AddSubExtend then
      -- The encoded shift is checked before the first register is read.
      `(tactic| (
        apply ReadyAt.atCases small $ref $act _ hc (x := $x)
        simp only [IsaWitness.Forms.Impl.Forms.AddSubExtend.execSpec,
          IsaWitness.Forms.Impl.Forms.AddSubExtend.execProg]
        split
        · exact ReadyAt.fault
        apply ReadyAt.directOpen small))
    else if name.getPrefix == `Divide then
      `(tactic| (apply readyAtReal small $ref $act _ hc (x := $x); apply ReadyAt.directOpen small))
    else `(tactic| (apply ReadyAt.atCases small $ref $act _ hc (x := $x); apply ReadyAt.directOpen small))
  -- A flag-setting form that also writes a register: `Direct.setOver`, see there.
  let flags := match name with
    | .str _ s => ["Adds","Subs","Adcs","Sbcs","Ands","Bics"].contains s
    | _ => false
  let write ← if flags && w % 32 != 31 then
      `(tactic| first | apply Direct.setOver | apply Direct.setUser)
    else `(tactic| apply Direct.setUser)
  evalTactic (← `(tactic| (
    have st : Static regLimits $data := Limits.ofTest (by decide +kernel)
    refine ⟨_,$data,regLimits,$x,rfl,st,by decide +kernel,
      by decide +kernel,by decide +kernel,?_⟩
    intro c hc
    have small := ($kit).restrict (S := openReads ($data).reads)
      fun l hl => $sub (openReads_mono st.reads hl)
    $step:tactic
    repeat' first | apply Direct.done | apply Direct.bump
                  | $write:tactic | apply Direct.set
                  | apply Direct.test | exact fun _ => rfl | exact fun _ _ => rfl
                  | exact fun _ _ _ => rfl
                  | decide +kernel)))

end CertiFFI.Card.Interrupt.Entry
end
