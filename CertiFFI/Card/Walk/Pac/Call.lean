/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Body
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
public import CertiFFI.Card.Bridge.Release.Instruction.Translation.TreeDisjoint
public import CertiFFI.Card.Execution.Assumptions.Premises
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import IsaWitness.Base.Tools.InputDecide
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.Release.Export.WalkCongr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.S3Pac.Prefix
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Walk.Regime
public import CertiFFI.Card.Walk.OpStepNop
public import IsaWitness.Release.Export.UserSveReached
public import IsaWitness.ModelIface.Step.Export.UserPacFail
public import OSWitness.Standard.V1CallLinuxDefs
public import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
public import CertiFFI.Card.Walk.Pac.Layout

/-! The two calls that PACIASP and AUTIASP make, with the kernel's switch for signing on or off. -/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## The calls of PACIASP and AUTIASP: signing may also be switched off by the kernel -/
namespace CertiFFI.Card.Walk.Pac
set_option autoImplicit false
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.ModelIface.Step.S3Pac
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
variable [IsaWitness.ModelIface.Step.StepFacts] [hWpDet : IsaWitness.ModelIface.Arch.S3PacWpDet.Facts]

/-- The switch of the kernel for key A (EnIA) that counts for user code. -/
noncomputable def switchedOn (r : Regs) : Bool :=
  (if hostAt r then _get_SCTLR_EL2_Type_EnIA (Register.SCTLR_EL2.get r) else _get_SCTLR_EL1_Type_EnIA (Register.SCTLR_EL1.get r)) != 0#1
/-- No higher level stops these instructions. -/
def NotTrapped (r : Regs) : Prop :=
  (el2At r && (_get_HCR_EL2_Type_API (Register.HCR_EL2.get r) == 0#1) &&
    ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 0#1) || (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r) == 0#1))) = false ∧
  (haveEL r EL3 && (_get_SCR_EL3_Type_API (Register.SCR_EL3.get r) == 0#1)) = false
/-- Key A of the running program. The program cannot read it; the kernel chooses it. -/
noncomputable def keyA (r : Regs) : BitVec 128 := pacKeyBits .ia r

/-- What a signed return address looks like at this state. -/
noncomputable def signedAt (r : Regs) (n : Nat) (p y : BitVec 64) : BitVec 64 :=
  if switchedOn r then signed n (ignored r) p y (keyA r) else p

theorem ends_same {α : Type} {t s : State} {m : SailM α} {v : α} (h : SameS t s) (k : Ends s m s v) : Ends t m s v := by
  obtain ⟨u, r, hu⟩ := k
  exact ⟨u, r, same_rc h hu⟩

theorem tail_off {t s : State} {k2 k3 : Nat} {x v : BitVec 64} {en : BitVec 1} {body : SailM (BitVec 64)}
    (on : en ≠ 0#1 → Ends t body s v) (off : en = 0#1 → x = v) (h : SameS t s) :
    Ends t (keyedTail k2 k3 x en false false body) s v := by
  by_cases e : en = 0#1
  · subst e; rw [← off rfl]
    exact ⟨s, rfl, by have := h; exact same_rc h ⟨by generalize s.regs = r; cases r; rfl, rfl, rfl⟩⟩
  · obtain ⟨u, r, hu⟩ := on e
    refine ⟨u, ?_, hu⟩
    rw [← r]
    have : (en == 0#1) = false := beq_eq_false_iff_ne.2 e
    simp only [keyedTail, this, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure]

theorem signs_same {t s : State} {c : IsaWitness.Std.Translate.Cfg} (S : Signs t c) (h : SameS t s)
    (local_ : ∀ s t : State, ∀ va, s.regs = t.regs → IsaWitness.Std.Translate.cfgAt s va = IsaWitness.Std.Translate.cfgAt t va) : Signs s c :=
  ⟨h.1 ▸ S.el0, h.1 ▸ S.no32, h.1 ▸ S.aa64, h.1 ▸ S.enc, h.1 ▸ S.ns, (local_ s t _ h.1).trans S.cfg, h.1 ▸ S.pauth, h.1 ▸ S.imp, h.1 ▸ S.q3⟩

theorem layout_same {t s : State} {n : Nat} {tb : Bool} (L : Layout t n tb) (h : SameS t s) : Layout s n tb := by
  have back : ∀ {u}, SameS s u → SameS t u := fun k => same_trans h k
  have fwd : ∀ {u}, SameS t u → SameS s u := fun k => ⟨k.1.trans h.1.symm, k.2.1.trans h.2.1.symm, k.2.2.trans h.2.2.symm⟩
  refine ⟨L.lo, L.hi, h.1 ▸ L.el0, h.1 ▸ L.imp, h.1 ▸ L.q3, ?_, ?_, ?_, ?_, ?_⟩
  · intro a z hz k; obtain ⟨u, r, q⟩ := L.tbi a z hz (back k); exact ⟨u, r, fwd q⟩
  · intro a z k; obtain ⟨u, r, q⟩ := L.mtx a z (back k); exact ⟨u, r, fwd q⟩
  · intro z k; obtain ⟨v, u, r, q⟩ := L.ranges z (back k); exact ⟨v, u, r, fwd q⟩
  · intro z k; obtain ⟨u, r, q⟩ := L.regime z (back k); exact ⟨u, by rw [h.1]; exact r, fwd q⟩
  · intro z k; obtain ⟨u, r, q⟩ := L.bottom z (back k); exact ⟨u, r, fwd q⟩

/-- **The call of PACIASP.** -/
theorem pacia_call {t : State} {c : IsaWitness.Std.Translate.Cfg} (S : Signs t c) (cfg : IsaWitness.Std.ReadyBtiStep.ExecutionConfig t.regs)
    (free : NotTrapped t.regs) (p y : BitVec 64) (user : ∀ i, 64 - c.txsz ≤ i → p.getLsbD i = false) :
    Ends t ((PacOp.add .ia p y).run) t (signedAt t.regs (64 - c.txsz) p y) := by
  change Ends t (AddPACIA p y) t _
  rw [split_AddPACIA]
  obtain ⟨s, r, h1, h2, h3⟩ := keyedPre_run 1299 1300 1301 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r) (fun _ => rfl) (fun _ => rfl)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA t cfg
  rw [free.1, free.2] at r
  have h : SameS t s := ⟨h1, h2, h3⟩
  refine ends_bind r ?_
  refine tail_off (fun e => ?_) (fun e => ?_) h
  · refine ends_same h ?_
    have : signedAt t.regs (64 - c.txsz) p y = signed (64 - c.txsz) (ignored t.regs) p y (keyA t.regs) := by
      unfold signedAt switchedOn; rw [ite_eq_left (by simpa using e)]
    rw [this]
    exact add_signed (layout_same (layout S) h) p y _ user
  · unfold signedAt switchedOn; rw [ite_eq_right (by simpa using e)]

/-- **The call of AUTIASP** on the address that PACIASP made, at a later state. -/
theorem autia_call {t : State} {c : IsaWitness.Std.Translate.Cfg} (S : Signs t c) (cfg : IsaWitness.Std.ReadyBtiStep.ExecutionConfig t.regs)
    (free : NotTrapped t.regs) (p y : BitVec 64) (user : ∀ i, 64 - c.txsz ≤ i → p.getLsbD i = false) :
    Ends t ((PacOp.auth .ia (signedAt t.regs (64 - c.txsz) p y) y false).run) t p := by
  change Ends t (AuthIA (signedAt t.regs (64 - c.txsz) p y) y false) t _
  rw [split_AuthIA]
  obtain ⟨s, r, h1, h2, h3⟩ := keyedPre_run 1323 1324 1325 (readReg Register.APIAKeyHi_EL1) (readReg Register.APIAKeyLo_EL1)
    (fun r => Register.APIAKeyHi_EL1.get r) (fun r => Register.APIAKeyLo_EL1.get r) (fun _ => rfl) (fun _ => rfl)
    _get_SCTLR_EL1_Type_EnIA _get_SCTLR_EL2_Type_EnIA _get_SCTLR_EL3_Type_EnIA t cfg
  rw [free.1, free.2] at r
  have h : SameS t s := ⟨h1, h2, h3⟩
  refine ends_bind r ?_
  refine tail_off (fun e => ?_) (fun e => ?_) h
  · refine ends_same h ?_
    have : signedAt t.regs (64 - c.txsz) p y = signed (64 - c.txsz) (ignored t.regs) p y (keyA t.regs) := by
      unfold signedAt switchedOn; rw [ite_eq_left (by simpa using e)]
    rw [this]
    exact auth_signed (layout_same (layout S) h) p y _ _ user
  · unfold signedAt switchedOn; rw [ite_eq_right (by simpa using e)]

end CertiFFI.Card.Walk.Pac
end
