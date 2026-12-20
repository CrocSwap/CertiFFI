/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Flags
public import CertiFFI.Card.Walk.Scalar
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Trace
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.AluKeep
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.FreeSite
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Forms.Conditional
set_option autoImplicit false
set_option maxRecDepth 20000

theorem negative {t : State} (h : Table.Flags t 8#4) :
    holds 13#4 t.regs.PSTATE = true ∧ holds 0#4 t.regs.PSTATE = false ∧
      holds 1#4 t.regs.PSTATE = true := by
  simp only [KitL1.holds_nzcv,h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem tagCmp {t : State} {v : BitVec 32} {x : BitVec 64} (hx : x = v.setWidth 64)
    (y : BitVec 32) (lt : v.toNat < y.toNat) (lo : y.toNat < 2^31)
    (flags : Table.Flags t (AddWithCarry (x.setWidth 32) (~~~y) 1#1).2) :
    Table.Flags t 8#4 := by
  rw [hx,BitVec.setWidth_setWidth_of_le v (by decide : 32 ≤ 64),BitVec.setWidth_eq,
    sub32_negative lt lo] at flags
  exact flags

theorem keepEq {s t : State} (h : FreeObj.Conds 27 s) (u : SvebM1b.UserKeptV1 s.regs t.regs) :
    FreeObj.Conds 28 t := by
  constructor <;> intro hidx <;> try contradiction
  have eq := h.eq27 rfl
  rw [KitL1.holds_nzcv] at eq ⊢
  rw [u.1.2.2.1,u.1.2.2.2.1,u.1.2.2.2.2.1,u.1.2.2.2.2.2.1]
  exact eq

theorem usedNZ {t : State} {v : BitVec 32} (lo : 2 ≤ v.toNat)
    (h : Table.Flags t (AddWithCarry v (~~~1#32) 1#1).2) : FreeObj.Conds 27 t := by
  constructor <;> intro hidx <;> try contradiction
  have z := h.2.1
  rw [KitL1.awc32_flags,Push.flag_z] at z
  have nz : IsZero (v + ~~~1#32 + (1#1).setWidth 32) = false := by
    change (v + ~~~1#32 + (1#1).setWidth 32 == 0#32) = false
    exact beq_false_of_ne (by bv_omega)
  rw [nz] at z
  rw [KitL1.holds_nzcv,z]
  rfl

theorem ownerEq {t : State} {g : Vector (BitVec 64) 31} (eq : g[8] = g[9])
    (h : Table.Flags t (IsaWitness.Forms.Impl.Forms.AddSubShift.result true true
      Push.cmpX8X9 (KitL1.onGpr g)).2) : FreeObj.Conds 21 t := by
  constructor <;> intro hidx <;> try contradiction
  rw [KitL1.holds_nzcv,h.2.1,DecRefV2.cmpX8X9_eq_z g eq]
  rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.FreeSite
end
