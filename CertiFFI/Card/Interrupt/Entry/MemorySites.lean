/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Interrupt.AccessPost
public import CertiFFI.Card.Interrupt.AccessStore
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Interrupt.Entry.SiteInputs

open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.LdstKit (spBad)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000


open IsaWitness.Forms.Impl.LdstKit (gprPairCalls gprPairChoices ldstCalls ldstChoices)
def pairLimits : Limits := ⟨LdstKit.ldstReads,gprPairCalls,gprPairChoices⟩
def indexLimits : Limits := ⟨LdstKit.ldstReads,ldstCalls,ldstChoices⟩

variable {P : VA → Prop} {p : RunStep} {v a : VA} {n : Nat}

theorem readAt (span : SpanAt P v n n) (clean : CleanSpan p v n)
    (size : ScalarSize n) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.read a n d) :=
  eq.symm ▸ Allowed.load size span clean

theorem writeAt (span : SpanAt P v n n) (size : ScalarSize n) (eq : a = v)
    (value : BitVec (n * 8)) :
    Allowed P p .MemOp_STORE (fun d => Mem.Call.write a n d value) :=
  eq.symm ▸ Allowed.store value size span

theorem readPairAt (span : SpanAt P v 16 8) (clean : CleanSpan p v 16) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.readP a 16 d true) :=
  eq.symm ▸ Allowed.loadPair span clean

theorem writePairWAt (span : SpanAt P v 8 8) (eq : a = v) (value : BitVec (8 * 8)) :
    Allowed P p .MemOp_STORE (fun d => Mem.Call.writeP a 8 d true value) :=
  eq.symm ▸ Allowed.storePairW value span

/-- These span proofs come directly from the recorded visit. A W pair
requires lane alignment, even when the pair crosses an eight-byte boundary. -/
theorem readWordAt {al} (span : SpanAt P v 4 al) (clean : CleanSpan p v 4) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.read a 4 d) :=
  eq.symm ▸ Allowed.load4 span clean

theorem readDoubleAt {al} (span : SpanAt P v 8 al) (clean : CleanSpan p v 8) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.read a 8 d) :=
  eq.symm ▸ Allowed.load8 span clean

theorem readWideAt {al} (span : SpanAt P v 16 al) (clean : CleanSpan p v 16) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.readP a 16 d true) :=
  eq.symm ▸ Allowed.loadPairAny span clean

theorem readPairWAt {al} (span : SpanAt P v 8 al) (div : 4 ∣ al)
    (clean : CleanSpan p v 8) (eq : a = v) :
    Allowed P p .MemOp_LOAD (fun d => Mem.Call.readP a 8 d true) :=
  eq.symm ▸ Allowed.loadPairW span div clean

theorem writePairLaneAt {al} (span : SpanAt P v 8 al) (div : 4 ∣ al)
    (eq : a = v) (value : BitVec (8 * 8)) :
    Allowed P p .MemOp_STORE (fun d => Mem.Call.writeP a 8 d true value) :=
  eq.symm ▸ Allowed.storePairWAt value span div

theorem writePairAt (span : SpanAt P v 16 8) (eq : a = v) (value : BitVec (16 * 8)) :
    Allowed P p .MemOp_STORE (fun d => Mem.Call.writeP a 16 d true value) :=
  eq.symm ▸ Allowed.storePair value span

end CertiFFI.Card.Interrupt.Entry
end

public meta section
namespace CertiFFI.Card.Interrupt.Entry
open Lean Meta Elab Tactic
open CertiFFI.Card.Walk.Decode CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Form name, operand slices and decoder sites of the byte, halfword, sign-extending,
register-offset and unscaled accesses. An unsigned immediate form lists no sites. -/
def narrowForm (w : Nat) : Option (String × List (Nat × Nat) × List Nat) :=
  let imm := [(10,12),(5,5),(0,5)]
  let short := [(12,9),(5,5),(0,5)]
  let reg := [(16,5),(13,3),(12,1),(5,5),(0,5)]
  match w &&& 0xffc00000 with
  | 0x39800000 | 0x39c00000 => some ("LdrsbImmU",(22,1) :: imm,[])
  | 0x79800000 | 0x79c00000 => some ("LdrshImmU",(22,1) :: imm,[])
  | 0xb9800000 => some ("LdrswImmU",imm,[])
  | _ => match w &&& 0xffe00c00 with
    | 0x78400400 => some ("LdrhImmPost",short,[4483,4484,4485])
    | 0x78000400 => some ("StrhImmPost",short,[4537,4538,4539])
    | 0x38600800 => some ("LdrbReg",reg,[4551,4552,4553])
    | 0x78600800 => some ("LdrhReg",reg,[4554,4555,4556])
    | 0x38a00800 | 0x38e00800 => some ("LdrsbReg",(22,1) :: reg,[4557,4558,4559])
    | 0x78a00800 | 0x78e00800 => some ("LdrshReg",(22,1) :: reg,[4560,4561,4562])
    | 0xb8a00800 => some ("LdrswReg",reg,[4563,4564,4565])
    | 0xb8200800 | 0xf8200800 => some ("StrReg",(30,1) :: reg,[4569,4570,4571])
    | 0x38200800 => some ("StrbReg",reg,[4572,4573,4574])
    | 0x78200800 => some ("StrhReg",reg,[4575,4576,4577])
    | 0x38800000 | 0x38c00000 => some ("Ldursb",(22,1) :: short,[4625,4626,4627])
    | 0x78800000 | 0x78c00000 => some ("Ldursh",(22,1) :: short,[4628,4629,4630])
    | 0xb8800000 => some ("Ldursw",short,[4631,4632,4633])
    | 0xb8000000 | 0xf8000000 => some ("Stur",(30,1) :: short,[4637,4638,4639])
    | 0x38000000 => some ("Sturb",short,[4640,4641,4642])
    | 0x78000000 => some ("Sturh",short,[4643,4644,4645])
    | 0x38400000 => some ("Ldurb",short,[4619,4620,4621])
    | 0x78400000 => some ("Ldurh",short,[4622,4623,4624])
    | _ => none

/-- Infer the candidate form and operands. The kernel checks selection, fields,
both EOD programs and access width. Leaves address and SP alignment to the row. -/
elab "memory_site " h:ident ", " span:term ", " c:term : tactic => withMainContext do
  let_expr SiteAt _ _ _ _ _ _ _ _ word := (← getMainTarget) | throwError "expected a replay SiteAt"
  let w ← closedNat (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) word)
  let code := w &&& 0xffc00000
  -- Register offsets share bits 31:22 with LDUR. Check the full mode
  -- before selecting unscaled or post-indexed immediate fields.
  let mode := w &&& 0xbfe00c00
  let narrow := narrowForm w
  let (name,layout) ← if let some (name,layout,_) := narrow then pure (name,layout)
  else if mode == 0xb8600800 then
    let (_,layout,_) ← memory w
    pure ("LdrReg",layout)
  else if code == 0x79400000 then
    pure ("LdrhImmU",[(10,12),(5,5),(0,5)])
  else if code == 0x39400000 then pure ("LdrbImmU",[(10,12),(5,5),(0,5)])
  else if code == 0x29400000 then pure ("LdpOffset",[(31,1),(15,7),(10,5),(5,5),(0,5)])
  else if code == 0xa9c00000 then pure ("LdpPre",[(31,1),(15,7),(10,5),(5,5),(0,5)])
  else if code == 0xa8800000 then pure ("StpPost",[(31,1),(15,7),(10,5),(5,5),(0,5)])
  else if w &&& 0xffe00c00 == 0x38400400 || w &&& 0xffe00c00 == 0x38000400 then
    pure (if code == 0x38400000 then "LdrbImmPost" else "StrbImmPost",[(12,9),(5,5),(0,5)])
  else if mode == 0xb8400000 || mode == 0xb8400400 || mode == 0xb8000400 then
    let name := if mode == 0xb8000400 then "StrImmPost"
      else if mode == 0xb8400400 then "LdrImmPost" else "Ldur"
    pure (name,[(30,1),(12,9),(5,5),(0,5)])
  else do
    let (_,layout,_) ← memory w
    let name ← match code with
      | 0xa9800000 => pure "StpPre"
      | 0xa9400000 => pure "LdpOffset"
      | 0xa8c00000 => pure "LdpPost"
      | 0xa9000000 | 0x29000000 => pure "StpOffset"
      | 0x39000000 => pure "StrbImmU"
      | 0x79000000 => pure "StrhImmU"
      | 0xb9000000 | 0xf9000000 => pure "StrImmU"
      | 0xb9400000 | 0xf9400000 => pure "LdrImmU"
      | _ => throwError "unsupported memory form"
    pure (name,layout)
  let pair := name.startsWith "Ldp" || name.startsWith "Stp"
  let load := name.startsWith "L"
  let indexed := name.endsWith "Reg"
  let unscaled := name.startsWith "Ldur" || name.startsWith "Stur"
  let signed := quote (name.startsWith "Ldrs" || name.startsWith "Ldurs")
  let bytes := 1 <<< (w >>> 30)
  let id := fun s => mkIdent ((`IsaWitness.Forms.Impl.Forms.LoadStore).str name |>.str s)
  let data := id "data"
  let ty := id "Fields"
  let args ← fields w layout
  let x ← `(term| ($args : $ty))
  let enc := id "encode"
  let literal ← PrettyPrinter.delab word
  evalTactic (← `(tactic| rw [← show $enc $x = $literal by decide +kernel]))
  let op ← if load then `(term| MemOp.MemOp_LOAD) else `(term| MemOp.MemOp_STORE)
  let access ← if load then do
      if code == 0x29400000 then `(term| readPairWAt $span (by decide +kernel) $c ?_)
      else if code == 0xa9400000 then `(term| readWideAt $span $c ?_)
      else if pair then `(term| readPairAt $span $c ?_)
      else if bytes == 4 then `(term| readWordAt $span $c ?_)
      else if bytes == 8 then `(term| readDoubleAt $span $c ?_)
      else `(term| readAt $span $c (by unfold ScalarSize; decide +kernel) ?_)
    else if code == 0x29000000 then `(term| writePairLaneAt $span (by decide +kernel) ?_)
    else if pair then `(term| writePairAt $span ?_)
    else `(term| writeAt $span (by unfold ScalarSize; decide +kernel) ?_)
  let scalarPost := name.endsWith "ImmPost"
  if pair || indexed || scalarPost || unscaled then
    let ds := id "dsz"
    let tc := id "tc"
    let off := id "offset"
    let post := quote (name == "LdpPost" || name == "StpPost")
    let wb := quote (name == "LdpPost" || name == "LdpPre" || name == "StpPre" || name == "StpPost")
    let shift := id "shiftOf"
    let rs := id "regsz"
    let q ← if indexed && load then
        `(term| loadSingleProg (.reg ($x).Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind
          ($x).opt) ($shift $x)) ($ds $x) ($rs $x) $signed ($x).Rn ($x).Rt)
      else if indexed then
        `(term| storeSingleProg (.reg ($x).Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind
          ($x).opt) ($shift $x)) ($ds $x) ($x).Rn ($x).Rt)
      else if unscaled && load then
        `(term| loadProg 4614 4615 ($ds $x) ($rs $x) $signed
          ($x).Rn ($x).Rt ($off $x) false false false (($x).Rn.toNat != 31))
      else if unscaled then
        `(term| storeProg 4614 4615 ($ds $x)
          ($x).Rn ($x).Rt ($off $x) false false false false (($x).Rn.toNat != 31))
      else if scalarPost && load then
        let width ← if name == "LdrbImmPost" || name == "LdrhImmPost" then `(term| 32) else `(term| LdrImmPost.regsz $x)
        `(term| IsaWitness.Release.Export.KitLoadPost.loadWbProg 4463 4464 ($ds $x) $width false
          ($x).Rn ($x).Rt ($off $x) true true)
      else if scalarPost then
        `(term| IsaWitness.Release.Export.KitStorePost.storeWbProg 4463 4464 ($ds $x) ($x).Rn ($x).Rt ($off $x) true true)
      else if load then
        `(term| pairLoadProg ($ds $x) false ($x).Rn ($x).Rt ($x).Rt2 ($off $x)
          $post $wb false false ($tc $x))
      else `(term| pairStoreProg ($ds $x) ($x).Rn ($x).Rt ($x).Rt2 ($off $x)
          $post $wb false false ($tc $x))
    let ks ← if let some (_,_,sites) := narrow then
        let ns := sites.toArray.map fun n => Syntax.mkNumLit (toString n)
        `(term| [$ns,*])
      else match name with
      | "LdrReg" => `(term| [4548,4549,4550])
      | "Ldur" => `(term| [4616,4617,4618])
      | "LdrImmPost" => `(term| [4465,4466,4467])
      | "LdrbImmPost" => `(term| [4474,4475,4476])
      | "StrImmPost" => `(term| [4519,4520,4521])
      | "StrbImmPost" => `(term| [4528,4529,4530])
      | _ => `(term| [])
    let lim ← if !pair then `(term| indexLimits) else `(term| pairLimits)
    evalTactic (← `(tactic|
      refine accessSingle $data $x $lim rfl (Limits.ofTest (by decide +kernel))
        ($h).short (by decide +kernel) (by decide +kernel) ($h).kit ($h).ref ($h).act (by decide +kernel)
        (ks := $ks) (q := $q) (by
          intro c hc
          cases hc with
          | head => exact ⟨false,rfl⟩
          | tail _ hc =>
            cases hc with
            | head => exact ⟨true,rfl⟩
            | tail _ hc => cases hc) (($h).calls _ $op) (($h).late _ _) ?_))
    let shape := if indexed && load then mkIdent ``AccessProgram.indexed
      else if indexed then mkIdent ``AccessProgram.writeIndexed
      else if unscaled && load then mkIdent ``AccessProgram.readOffset
      else if unscaled then mkIdent ``AccessProgram.writeOffset
      else if scalarPost && load then mkIdent ``AccessProgram.readPost
      else if scalarPost then mkIdent ``AccessProgram.writePost
      else if load then mkIdent ``AccessProgram.loadPair else mkIdent ``AccessProgram.storePair
    evalTactic (← `(tactic| apply $shape))
    if pair then evalTactic (← `(tactic| case lse => intro r e; subst r; exact ($h).lse))
  else
    let spec := id "execSpec"
    let shape := if load then mkIdent ``AccessProgram.load else mkIdent ``AccessProgram.store
    evalTactic (← `(tactic|
      refine accessSite $data $x loadLimits rfl (Limits.ofTest (by decide +kernel))
        ($h).short (by decide +kernel) (by decide +kernel) ($h).kit ($h).ref ($h).act (by decide +kernel)
        (E := $spec) rfl (($h).calls _ $op) (($h).late _ _) ?_))
    evalTactic (← `(tactic| apply $shape))
  if indexed then
    evalTactic (← `(tactic| case' mem => intro r e s f; subst r; subst s; refine $access))
  else
    evalTactic (← `(tactic| case' mem => intro r e; subst r; refine $access))
  if (w >>> 5) % 32 == 31 then
    evalTactic (← `(tactic| case' sp => intro _ r e; subst r; refine ($h).stack _ ?_))
  else evalTactic (← `(tactic| case sp => intro eq; apply False.elim; revert eq; decide +kernel))

end CertiFFI.Card.Interrupt.Entry
end
