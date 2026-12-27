/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SingleFaultOrder
public import CertiFFI.Card.Execution.Release.Export.CheckedTable
open IsaWitness.Release.Export.Faults (FaultOrder)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SingleFaultOrder
set_option autoImplicit false
open IsaWitness.Forms.Impl.Forms.LoadStore CertiFFI.Card.Execution.Memory.Lanes

private theorem lit_read (n : Nat) (sg : Bool) (rt : BitVec 5) (off : BitVec 64) :
    ErrorOrder (litProg n sg rt off) := by
  intro pc
  refine eo_accGPR _ _ _ _ fun _ => .inl ⟨fun _ h => h, fun _ => ?_⟩
  exact errorOrder_of_calls_raises (setX_quiet _ _ speTail_quiet).1
    (setX_quiet _ _ speTail_quiet).2

private theorem pre_base (rn : BitVec 5) {k : BitVec 64 → Prog}
    (h : ∀ a, ErrorOrder (k a)) : ErrorOrder (pbaseProg rn k) := by
  unfold pbaseProg
  split <;> exact h

private theorem eo_spe : ErrorOrder speTail :=
  errorOrder_of_calls_raises speTail_quiet.1 speTail_quiet.2

private theorem prefetch (a b : Nat) (rn : BitVec 5) (tc : Bool) :
    ErrorOrder (prefetchProg a b rn tc) :=
  eo_accGPR _ _ _ _ fun _ => pre_base rn fun _ => eo_spe

private theorem authCheck (rn : BitVec 5) {p : Prog} (h : ErrorOrder p) :
    ErrorOrder (spCheckIf rn p) := by
  unfold spCheckIf
  split
  · exact ⟨.inl ⟨fun _ h => h, fun _ => h⟩, h⟩
  · exact h

private theorem authLoad (rn rt : BitVec 5) (off : BitVec 64) (key wb tc : Bool) :
    ErrorOrder (ldraProg rn rt off key wb tc) := by
  unfold ldraProg
  refine eo_accGPR _ _ _ _ fun acc => ?_
  have tail : ∀ w u, ErrorOrder (ldraTail rn rt off key w u acc) := by
    intro w u
    unfold ldraTail
    refine pre_base rn fun _ => .inl ⟨fun _ h => h, fun _ => authCheck rn ?_⟩
    refine .inl ⟨fun _ h => h, fun _ => ?_⟩
    exact errorOrder_of_calls_raises (setX_quiet _ _ (wbTail_quiet _ _ _ _)).1
      (setX_quiet _ _ (wbTail_quiet _ _ _ _)).2
  unfold ldraOverlap
  split
  · intro v
    dsimp only
    split
    · trivial
    · trivial
    · apply tail
    · apply tail
  · apply tail

theorem checkedLiteral :
    ∀ f ∈ formsLiteral, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    fo_cons LdrLit.data rfl (by decide)
      (eo_btiCases LdrLit.execSpec _ [] fun _ => lit_read _ _ _ _) <|
    fo_cons LdrswLit.data rfl (by decide)
      (eo_btiCases LdrswLit.execSpec _ [] fun _ => lit_read _ _ _ _) <|
    fo_cons PrfmLit.data rfl (by decide)
      (eo_btiCases PrfmLit.execSpec _ [] fun _ _ => eo_accGPR _ _ _ _ fun _ => eo_spe) <|
    fo_cons Rprfm.data rfl (by decide)
      (eo_btiCases Rprfm.execSpec _ [] fun _ => pre_base _ fun _ _ => trivial) <|
    fo_cons PrfmReg.data rfl (by decide)
      (eo_eodCases PrfmReg.D _ [4566, 4567, 4568] fun b _ => eo_eodW b fun _ =>
        eo_bumps Forms.AddSubExtend.extendSites (prefetch _ _ _ _)) <|
    fo_cons Prfum.data rfl (by decide)
      (eo_eodCases Prfum.D _ [4634, 4635, 4636] fun b _ => eo_eodW b (prefetch _ _ _ _)) <|
    fo_cons PrfmImm.data rfl (by decide)
      (eo_eodCases PrfmImm.D _ [4680, 4681, 4682] fun b _ => eo_eodW b (prefetch _ _ _ _)) <|
    fo_cons Ldra.data rfl (by decide)
      (eo_eodCases Ldra.D _ [] fun b _ =>
        ⟨eo_eodW b (authLoad _ _ _ _ _ _), eo_eodW b trivial⟩) <|
    fun _ h => nomatch h

open IsaWitness.Forms.Impl.Forms.IntegerPac

private theorem pac_output (d p n : BitVec 5) (sp : Bool)
    (op : BitVec 64 → BitVec 64 → PacOp) :
    ErrorOrder (RegisterPac.output d p n sp op) := by
  intro _ _
  refine .inl ⟨fun _ h => h, fun _ => ?_⟩
  exact errorOrder_of_calls_raises (.setRegs .done) (.setRegs .done)

private theorem pac_program (b : Bool) (z : BitVec 1) (d n : BitVec 5)
    (op : BitVec 64 → BitVec 64 → PacOp) :
    ErrorOrder (RegisterPac.program b z d n op) :=
  ⟨eo_eodW b (pac_output _ _ _ _ _), eo_eodW b trivial⟩

theorem checkedPac :
    ∀ f ∈ formsPacOrder.take 10, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    fo_cons Autda.data rfl (by decide)
      (eo_eodCases Autda.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Autdb.data rfl (by decide)
      (eo_eodCases Autdb.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Autia.data rfl (by decide)
      (eo_eodCases Autia.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Autib.data rfl (by decide)
      (eo_eodCases Autib.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Pacda.data rfl (by decide)
      (eo_eodCases Pacda.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Pacdb.data rfl (by decide)
      (eo_eodCases Pacdb.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Pacia.data rfl (by decide)
      (eo_eodCases Pacia.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Pacib.data rfl (by decide)
      (eo_eodCases Pacib.program _ [] fun _ _ => pac_program _ _ _ _ _) <|
    fo_cons Pacga.data rfl (by decide)
      (eo_eodCases Pacga.program _ [] fun b _ =>
        ⟨eo_eodW b (pac_output _ _ _ _ _), eo_eodW b trivial⟩) <|
    fo_cons Xpac.data rfl (by decide)
      (eo_eodCases Xpac.program _ [] fun b _ =>
        ⟨eo_eodW b (pac_output _ _ _ _ _), eo_eodW b trivial⟩) <|
    fun _ h => nomatch h

end CertiFFI.Card.Execution.Release.Export.SingleFaultOrder
