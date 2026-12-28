/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0AccessFrame

open IsaWitness.Release.TwoRun.ScalarIndex (Op n word)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore


attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
open CertiFFI.Card.Entry OSWitness.Machine
open CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun.ScalarIndex hiding Op word

variable {E : Env} {P : BitVec 64 → Prop} {p : RunStep} {c : Context}
  {align : Nat}

open CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg SvebM1b
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open IsaWitness.Std.Translate (el0ReadByte?)
open IsaWitness.Forms.Impl


theorem setupReadAt {op : Listing.Op} {r0 : Regs} (x : IsaWitness.Release.TwoRun.ScalarIndex.Op)
    (h : Retired E P p op align)
    (sh : CertiFFI.Card.Entry.shape op = .memory (accessAt x (n x) false))
    (eq : op.encode = IsaWitness.Release.TwoRun.ScalarIndex.word x)
    (full : IsaWitness.Forms.Export.Inventory.fullData x.form = some x.data)
    (shape : IsaWitness.Release.TwoRun.ScalarIndex.Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Read.prog x))
    (no : x.post = true → x.rn.toNat ≠ 31)
    (size : n x = 1 ∨ n x = 2 ∨ n x = 4 ∨ n x = 8)
    (cf : classifyForm op.encode = some x.form)
    (m : memCheck op.encode = true)
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    Setup r0 (seeReset p.post) := by
  let d := accessAt x (n x) false
  have a : d.Valid E P p align := by
    have acc := h.access
    rw [sh] at acc
    exact acc
  have perm : Access.Read p (d.addr p.pre) (n x) := a.permission
  have r := h.cursor.ready
  have av := memAvoidOfCheck m (w := op.encode) rfl
  rw [eq] at r cf av
  obtain ⟨_,_,_,b⟩ := r.start
  have site : LineCert.siteLoadUB (IsaWitness.Release.TwoRun.ScalarIndex.word x) x.form.seeIndex x.dsz x.rn
      (CT0AccessFrame.delta x) (seeReset p.pre) := by
    refine CertiFFI.Card.Walk.Site.siteLoadUB_of_view (inv := fullInventory)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      _ _ _ _ _ b.H h.cursor.bt h.cursor.sep a.stack ?_ perm.readable perm.normal a.span.low
    rcases size with u|u|u|u <;> unfold n at u <;> simp [u]
  have ag := CT0AccessFrame.loadAgree r cf full shape no site cyc
  exact init.step r (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep r av (fun _ a => a) ag cyc init.walk) zero

theorem setupWriteAt {op : Listing.Op} {r0 : Regs} (x : IsaWitness.Release.TwoRun.ScalarIndex.Op)
    (h : Retired E P p op (n x))
    (sh : CertiFFI.Card.Entry.shape op = .memory (accessAt x (n x) true))
    (eq : op.encode = IsaWitness.Release.TwoRun.ScalarIndex.word x)
    (full : IsaWitness.Forms.Export.Inventory.fullData x.form = some x.data)
    (shape : IsaWitness.Release.TwoRun.ScalarIndex.Shape x (IsaWitness.Release.TwoRun.ScalarIndex.Write.prog x))
    (no : x.post = true → x.rn.toNat ≠ 31)
    (size : n x = 1 ∨ n x = 2 ∨ n x = 4 ∨ n x = 8)
    (cf : classifyForm op.encode = some x.form)
    (m : memCheck op.encode = true)
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    Setup r0 (seeReset p.post) := by
  let d := accessAt x (n x) true
  have a : d.Valid E P p (n x) := by
    have acc := h.access
    rw [sh] at acc
    exact acc
  have perm : WriteNormalOK E p.pre (d.addr p.pre) (n x) := a.permission
  have r := h.cursor.ready
  have av := memAvoidOfCheck m (w := op.encode) rfl
  rw [eq] at r cf av
  obtain ⟨_,_,_,b⟩ := r.start
  have site : LineCert.siteStoreUB (IsaWitness.Release.TwoRun.ScalarIndex.word x) x.form.seeIndex x.dsz x.rn
      (CT0AccessFrame.delta x) (seeReset p.pre) := by
    refine CertiFFI.Card.Walk.Site.siteStoreUB_of_view (inv := fullInventory)
      (hCL := IsaWitness.Export.C2.cfgAtControlLocal) (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      _ _ _ _ _ b.H h.cursor.bt h.cursor.sep a.stack perm.access.wr ?_ ?_ a.span.low
    · change isAligned (d.addr p.pre) (n x) = true
      simp [isAligned,a.span.aligned]
    rcases size with u|u|u|u <;> unfold n at u <;> simp [u]
  have ag := CT0AccessFrame.storeAgree r cf full shape no site cyc
  exact init.step r (IsaWitness.Release.Export.CardJoinKit.formAvoidsOkPL_append_drop av) cyc
    (CT0Frames.walkStep r av (fun _ a => a) ag cyc init.walk) zero

def scalarCheck (d : Nat) : Listing.Op → Bool
  | .ldur x => memCheck (Ldur.encode x) && decide (
      classifyForm (Ldur.encode x) = some Ldur.form ∧
      (d = n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x) ∨ n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x) = 4))
  | .ldrU x => memCheck (LdrImmU.encode x) && decide (
      classifyForm (LdrImmU.encode x) = some LdrImmU.form ∧
      (d = n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) ∨ n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) = 4))
  | .ldrPost x => memCheck (LdrImmPost.encode x) && decide (
      classifyForm (LdrImmPost.encode x) = some LdrImmPost.form ∧
      (LdrImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31) ∧
      (d = n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x) ∨ n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x) = 4))
  | .ldrbU x => memCheck (LdrbImmU.encode x) && decide (
      classifyForm (LdrbImmU.encode x) = some LdrbImmU.form ∧
      d = 1)
  | .ldrbPost x => memCheck (LdrbImmPost.encode x) && decide (
      classifyForm (LdrbImmPost.encode x) = some LdrbImmPost.form ∧
      (LdrbImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31) ∧
      d = 1)
  | .strU x => memCheck (StrImmU.encode x) && decide (
      classifyForm (StrImmU.encode x) = some StrImmU.form ∧
      d = n (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x))
  | .strPost x => memCheck (StrImmPost.encode x) && decide (
      classifyForm (StrImmPost.encode x) = some StrImmPost.form ∧
      (StrImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31) ∧
      d = n (IsaWitness.Release.TwoRun.ScalarIndex.Write.strPost x))
  | .strbU x => memCheck (StrbImmU.encode x) && decide (
      classifyForm (StrbImmU.encode x) = some StrbImmU.form ∧
      d = 1)
  | .strbPost x => memCheck (StrbImmPost.encode x) && decide (
      classifyForm (StrbImmPost.encode x) = some StrbImmPost.form ∧
      (StrbImmPost.overlap x = false ∧ x.Rn.toNat ≠ 31) ∧
      d = 1)
  | _ => false

/-- Only a four-byte load below natural alignment consumes the extra event lemma. -/
def scalarEvents (d : Nat) : Listing.Op → Prop
  | .ldur x => d ≠ n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x) → IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents
  | .ldrU x => d ≠ n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) → IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents
  | .ldrPost x => d ≠ n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x) → IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents
  | _ => True

private theorem readMode {d len : Nat} (md : d = len ∨ len = 4)
    (e : d ≠ len → IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents) : d = len ∨ (len = 4 ∧ IsaWitness.Release.TwoRun.ScalarIndex.Read.NormalEvents) := by
  by_cases h : d = len
  · exact .inl h
  exact .inr ⟨md.resolve_left h,e h⟩

theorem scalarStep {op : Listing.Op} (point : Point) (ok : scalarCheck align op = true)
    (h : Retired E P p op align) (priv : StorePrivate c P p.pre op)
    (events : scalarEvents align op)
    (cyc : UserCycle Rat fullInventory p.pre p.post) (init : Setup c.r0 (seeReset p.pre))
    (zero : p.post.regs.PSTATE.BTYPE = 0#2) :
    (rule point op).view c E p.pre ∧ Setup c.r0 (seeReset p.post) := by
  unfold scalarCheck at ok
  split at ok
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,md⟩ := ok
    refine ⟨retiredLdur (c := c) h (readMode md events),?_⟩
    exact setupReadAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur x) h rfl rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldurShape x)
      (by intro he; cases he)
      (by simp only [n,IsaWitness.Release.TwoRun.ScalarIndex.Read.ldur,Ldur.dsz]; split <;> decide +kernel) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,md⟩ := ok
    refine ⟨retiredLdr (c := c) h (readMode md events),?_⟩
    exact setupReadAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr x) h rfl rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrShape x)
      (by intro he; cases he)
      (by simp only [n,IsaWitness.Release.TwoRun.ScalarIndex.Read.ldr,LdrImmU.dsz]; split <;> decide +kernel) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,ov,md⟩ := ok
    refine ⟨retiredLdrPost (c := c) h ov (readMode md events),?_⟩
    exact setupReadAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost x) h rfl rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPostShape x ov.1)
      (fun _ => ov.2) (by simp only [n,IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrPost,LdrImmPost.dsz]; split <;> decide +kernel) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,rfl⟩ := ok
    refine ⟨retiredLdrb (c := c) h,?_⟩
    have size : n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbU x) = 1 := by
      change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
    exact setupReadAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbU x) h (by rw [size]; rfl) rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbUShape x)
      (by intro he; cases he) (Or.inl size) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,ov,rfl⟩ := ok
    refine ⟨retiredLdrbPost (c := c) h ov,?_⟩
    have size : n (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrb x) = 1 := by
      change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
    exact setupReadAt (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrb x) h (by rw [size]; rfl) rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Read.ldrbShape x ov.1)
      (fun _ => ov.2) (Or.inl size) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,rfl⟩ := ok
    refine ⟨retiredStr (c := c) h (priv _ rfl rfl),?_⟩
    exact setupWriteAt (IsaWitness.Release.TwoRun.ScalarIndex.Write.str x) h rfl rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Write.strShape x)
      (by intro he; cases he)
      (by simp only [n,IsaWitness.Release.TwoRun.ScalarIndex.Write.str,StrImmU.dsz]; split <;> decide +kernel) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,ov,rfl⟩ := ok
    refine ⟨retiredStrPost (c := c) h ov priv,?_⟩
    exact setupWriteAt (IsaWitness.Release.TwoRun.ScalarIndex.Write.strPost x) h rfl rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Write.strPostShape x ov.1)
      (fun _ => ov.2) (by simp only [n,IsaWitness.Release.TwoRun.ScalarIndex.Write.strPost,StrImmPost.dsz]; split <;> decide +kernel) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,rfl⟩ := ok
    refine ⟨retiredStrb (c := c) h priv,?_⟩
    have size : n (strbOp x) = 1 := by
      change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
    rw [← size] at h
    exact setupWriteAt (strbOp x) h (by rw [size]; rfl) rfl rfl (strbShape x)
      (by intro he; cases he) (Or.inl size) cf m cyc init zero
  · rename_i x
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨m,cf,ov,rfl⟩ := ok
    refine ⟨retiredStrbPost (c := c) h ov priv,?_⟩
    have size : n (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x) = 1 := by
      change IsaWitness.Forms.Impl.LdstKit.dbytes 8 = 1; decide +kernel
    rw [← size] at h
    exact setupWriteAt (IsaWitness.Release.TwoRun.ScalarIndex.Write.strb x) h (by rw [size]; rfl) rfl rfl (IsaWitness.Release.TwoRun.ScalarIndex.Write.strbShape x ov.1)
      (fun _ => ov.2) (Or.inl size) cf m cyc init zero
  · cases ok

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
