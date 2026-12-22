/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Interrupt.AccessPost
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.SiteInputs

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export.KitLdpPost (baseVal)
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

end CertiFFI.Programs.Signer.Runtime.EntryCard
end

public meta section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open Lean Meta Elab Tactic
open CertiFFI.Card.Walk.Decode CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Infer the candidate form and operands. The kernel checks selection, fields,
both EOD programs and access width. Leaves address and SP alignment to the row. -/
elab "memory_site " h:ident ", " span:term ", " c:term : tactic => withMainContext do
  let_expr SiteAt _ _ _ _ _ _ _ _ word := (← getMainTarget) | throwError "expected a replay SiteAt"
  let w ← closedNat (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) word)
  let code := w &&& 0xffc00000
  -- Register offsets share bits 31:22 with LDUR. Check the full mode
  -- before selecting unscaled or post-indexed immediate fields.
  let mode := w &&& 0xbfe00c00
  let indexed := mode == 0xb8600800
  let (name,layout) ← if indexed then
    let (_,layout,_) ← memory w
    pure ("LdrReg",layout)
  else if code == 0x79400000 then
    pure ("LdrhImmU",[(10,12),(5,5),(0,5)])
  else if code == 0x39400000 then pure ("LdrbImmU",[(10,12),(5,5),(0,5)])
  else if code == 0x29400000 then pure ("LdpOffset",[(31,1),(15,7),(10,5),(5,5),(0,5)])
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
      else if !indexed && (code == 0xb8400000 || code == 0xb9400000) then `(term| readWordAt $span $c ?_)
      else if pair then `(term| readPairAt $span $c ?_)
      else `(term| readAt $span $c (by unfold ScalarSize; decide +kernel) ?_)
    else if code == 0x29000000 then `(term| writePairLaneAt $span (by decide +kernel) ?_)
    else if pair then `(term| writePairAt $span ?_)
    else `(term| writeAt $span (by unfold ScalarSize; decide +kernel) ?_)
  let scalarPost := name.endsWith "ImmPost"
  if pair || indexed || scalarPost || name == "Ldur" then
    let ds := id "dsz"
    let tc := id "tc"
    let off := id "offset"
    let post := quote (name == "LdpPost" || name == "StpPost")
    let wb := quote (name == "LdpPost" || name == "StpPre" || name == "StpPost")
    let q ← if indexed then
        `(term| loadSingleProg (.reg ($x).Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind
          ($x).opt) (LdrReg.shiftOf $x)) ($ds $x) (LdrReg.regsz $x) false ($x).Rn ($x).Rt)
      else if name == "Ldur" then
        `(term| loadProg 4614 4615 ($ds $x) (Ldur.regsz $x) false
          ($x).Rn ($x).Rt ($off $x) false false false (($x).Rn.toNat != 31))
      else if scalarPost && load then
        let width ← if name == "LdrbImmPost" then `(term| 32) else `(term| LdrImmPost.regsz $x)
        `(term| KitLoadPost.loadWbProg 4463 4464 ($ds $x) $width false
          ($x).Rn ($x).Rt ($off $x) true true)
      else if scalarPost then
        `(term| KitStorePost.storeWbProg 4463 4464 ($ds $x) ($x).Rn ($x).Rt ($off $x) true true)
      else if load then
        `(term| pairLoadProg ($ds $x) false ($x).Rn ($x).Rt ($x).Rt2 ($off $x)
          $post $wb false false ($tc $x))
      else `(term| pairStoreProg ($ds $x) ($x).Rn ($x).Rt ($x).Rt2 ($off $x)
          $post $wb false false ($tc $x))
    let ks ← match name with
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
        ($h).ldst (by decide +kernel) (by decide +kernel) ($h).kit ($h).bt (by decide +kernel)
        (ks := $ks) (q := $q) (by
          intro c hc
          cases hc with
          | head => exact ⟨false,rfl⟩
          | tail _ hc =>
            cases hc with
            | head => exact ⟨true,rfl⟩
            | tail _ hc => cases hc) (($h).calls _ $op) (($h).late _ _) ?_))
    let shape := if indexed then mkIdent ``AccessProgram.indexed
      else if name == "Ldur" then mkIdent ``AccessProgram.readOffset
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
        ($h).ldst (by decide +kernel) (by decide +kernel) ($h).kit ($h).bt (by decide +kernel)
        (E := $spec) rfl (($h).calls _ $op) (($h).late _ _) ?_))
    evalTactic (← `(tactic| apply $shape))
  if indexed then
    evalTactic (← `(tactic| case' mem => intro r e s f; subst r; subst s; refine $access))
  else
    evalTactic (← `(tactic| case' mem => intro r e; subst r; refine $access))
  if (w >>> 5) % 32 == 31 then
    evalTactic (← `(tactic| case' sp => intro _ r e; subst r; refine ($h).stack _ ?_))
  else evalTactic (← `(tactic| case sp => intro eq; apply False.elim; revert eq; decide +kernel))

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
