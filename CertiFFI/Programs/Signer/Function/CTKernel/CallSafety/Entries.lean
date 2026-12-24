/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.ReturnSite
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone.CtGejToAffineEntry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone.CtFeInvEntry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone.CtGejDoubleEntry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone.CtEcdsaVerifyKeyEntry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone.CtTableSelectEntry

/-! Retain the exact standalone entry, its grants and both inhabited machine states.
These are local caller starts. Reaching a BL requires a further prefix proof. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Entries
open CertiFFI.Card.Entry.CallSafety.Return
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open FunctionEntry OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 40000

structure Start (P : State → Prop) where
  site : FunctionEntry args.ret
  ready : ∀ i : Fin 2, P (site.start i)

def initialSnap (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, el0ReadByte? (seeReset s)⟩

theorem Start.prefix {P : State → Prop} (w : Start P) (i : Fin 2) :
    P (w.site.start i) ∧ Prefix env 0 w.site.pc (w.site.start i)
      (initialSnap (w.site.start i)) (w.site.start i) :=
  ⟨w.ready i, Prefix.start (w.site.initial i) ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩⟩

open CtGejToAffine in
def ct_gej_to_affine : Start (Ready env scope (fixture args.ret)) := ⟨site args.ret, ready args.ret⟩
open CtFeInv in
def ct_fe_inv : Start (Ready env scope (fixture args.ret)) := ⟨site args.ret, ready args.ret⟩
open CtGejDouble in
def ct_gej_double : Start (Ready env scope (fixture args.ret)) := ⟨site args.ret, ready args.ret⟩
open CtEcdsaVerifyKey in
def ct_ecdsa_verify_key : Start (Ready env scope (fixture args.ret)) := ⟨site args.ret, ready args.ret⟩
open CtTableSelect in
def ct_table_select (idx : BitVec 64) (h : idx.toNat < 16) :
    Start (Ready env scope (fixture args.ret idx)) := ⟨site args.ret idx, ready args.ret idx h⟩

end CertiFFI.Programs.Signer.Function.CTKernel.CallSafety.Entries
end
