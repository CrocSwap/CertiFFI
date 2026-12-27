/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP1

/-! # User D1167: Full `FaultOrder` on all 9 Register-Offset Load/Store forms (Row 302) -/

open IsaWitness.Release.Export.Faults (FaultArg FaultOrder)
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

private theorem faultArg_of_ne_take {α : Type} (s : State) (c : Call α)
    (hne : c.kind ≠ .takeException) : FaultArg s c := by
  cases c with
  | exc e =>
    cases e with
    | takeException _ _ _ _ => exact absurd rfl hne
    | _ => trivial
  | _ => trivial

private theorem callArgs_of_noTake {ks : List CallKind}
    (hno : CallKind.takeException ∉ ks) {p : Prog} (hc : p.Calls ks) :
    ∀ G, p.CallArgs @FaultArg G := by
  induction hc with
  | done => intro _; trivial
  | raise => intro _; trivial
  | setRegs _ ih => intro _; exact ih _
  | bump _ ih => intro _; exact ih _
  | skip _ ih => intro _; exact ih _
  | peek _ ih => intro _ v; exact ih v _
  | choose _ ih => intro _ v; exact ih v _
  | test _ _ ih1 ih2 => intro _; exact ⟨ih1 _, ih2 _⟩
  | call hmem _ ih =>
    intro _
    exact ⟨fun s _ => faultArg_of_ne_take s _ (fun h => hno (h ▸ hmem s)),
      fun v => ih v _⟩

theorem speTail_quiet : speTail.Calls [] ∧ speTail.Raises [] :=
  ⟨.test (.setRegs .done) .done, .test (.setRegs .done) .done⟩

theorem setX_quiet (r : BitVec 5) (v : BitVec 64) {k : Prog}
    (hk : k.Calls [] ∧ k.Raises []) : (setX r v k).Calls [] ∧ (setX r v k).Raises [] :=
  ⟨.setRegs hk.1, .setRegs hk.2⟩

private theorem setBase_quiet (r : BitVec 5) (v : BitVec 64) {k : Prog}
    (hk : k.Calls [] ∧ k.Raises []) : (setBase r v k).Calls [] ∧ (setBase r v k).Raises [] := by
  unfold setBase
  split
  · exact ⟨.setRegs hk.1, .setRegs hk.2⟩
  · exact setX_quiet r v hk

theorem wbTail_quiet (rn : BitVec 5) (wb wbU : Bool) (addr : BitVec 64) :
    (wbTail rn wb wbU addr).Calls [] ∧ (wbTail rn wb wbU addr).Raises [] := by
  unfold wbTail
  split
  · split
    · exact ⟨.choose fun _ => (setBase_quiet rn _ speTail_quiet).1,
        .choose fun _ => (setBase_quiet rn _ speTail_quiet).2⟩
    · exact setBase_quiet rn addr speTail_quiet
  · exact speTail_quiet

theorem eo_accGPR (op : MemOp) (na unpriv tc : Bool)
    {k : AccessDescriptor → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (Std.Mem.accGPRProg op na unpriv tc k) := by
  unfold Std.Mem.accGPRProg
  exact fun _ _ => h _

private theorem eo_base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact ⟨.inl ⟨fun _ h => h, fun _ => h⟩, h⟩
  · exact h

private theorem eo_storeData (dsz : Nat) (rt : BitVec 5) (rtU : Bool)
    {k : BitVec dsz → Prog} (h : ∀ v, ErrorOrder (k v)) :
    ErrorOrder (storeDataProg dsz rt rtU k) := by
  unfold storeDataProg
  split
  · exact fun _ => h _
  · exact fun _ => h _

theorem eo_bumps (ks : List Nat) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons _ _ ih => exact ih

theorem eo_eodW (b : Bool) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.EodCases.eodW b p) := by
  cases b
  · exact hp
  · exact ⟨.inl ⟨fun _ h => h, fun _ => hp⟩, hp⟩

theorem eo_eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b x, ErrorOrder (D b x)) :
    ∀ cs ∈ Impl.EodCases.cases D see ks, ∀ (real : Type) [SailReal real] x,
      ErrorOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl ⟨rfl, eo_bumps ks (h false x)⟩
  · exact .inl ⟨rfl, eo_bumps ks (h true x)⟩

private theorem eo_regDecode (ok b : Bool) (ks : List Nat) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (regDecode ok b ks p) := by
  unfold regDecode
  split
  · exact eo_bumps ks (eo_eodW b hp)
  · exact eo_eodW b (by unfold undefProg; trivial)

private theorem eo_regLoad (dsz rsz : Nat) (sg : Bool) (rn rt rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) :
    ErrorOrder (regLoadProg dsz rsz sg rn rt rm ext sh) := by
  unfold regLoadProg
  intro _
  apply eo_bumps
  unfold loadProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  refine .inl ⟨fun _ h => h, fun d => ?_⟩
  exact errorOrder_of_calls_raises (setX_quiet _ _ (wbTail_quiet _ _ _ _)).1
    (setX_quiet _ _ (wbTail_quiet _ _ _ _)).2

private theorem eo_regStore (dsz : Nat) (rn rt rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) :
    ErrorOrder (regStoreProg dsz rn rt rm ext sh) := by
  unfold regStoreProg
  intro _
  apply eo_bumps
  unfold storeProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  apply eo_storeData
  intro d
  refine .inl ⟨fun _ h => h, fun _ => ?_⟩
  exact errorOrder_of_calls_raises (wbTail_quiet _ _ _ _).1 (wbTail_quiet _ _ _ _).2

/-- All 9 register-offset load and store forms (LDR, LDRB, LDRH, LDRSB, LDRSH, LDRSW,
STR, STRB, STRH). -/
def formsRegLoadStore : List Form :=
  [ Forms.LoadStore.LdrReg.form, Forms.LoadStore.LdrbReg.form, Forms.LoadStore.LdrhReg.form,
    Forms.LoadStore.LdrsbReg.form, Forms.LoadStore.LdrshReg.form, Forms.LoadStore.LdrswReg.form,
    Forms.LoadStore.StrReg.form, Forms.LoadStore.StrbReg.form, Forms.LoadStore.StrhReg.form ]

theorem fo_cons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d)
    (hNoTake : CallKind.takeException ∉ d.calls)
    (hOrd : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, ErrorOrder (cs.prog real x))
    (rest : ∀ g ∈ fs, ∀ w : FormWitness g, fullInventory g = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)) :
    ∀ g ∈ f :: fs, ∀ w : FormWitness g, fullInventory g = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · have can : fullInventory g = some (fullInstance.valid g d eq).toWitness := by
      unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
      split
      · rename_i d' hd; cases Option.some.inj (hd.symm.trans eq); rfl
      · rename_i hd; rw [eq] at hd; cases hd
    obtain rfl := Option.some.inj (can.symm.trans hw)
    refine ⟨hNoTake, fun cs hcs real _ x => ⟨hOrd cs hcs real x, ?_⟩⟩
    exact callArgs_of_noTake hNoTake ((fullInstance.valid g d eq).toWitness.effects.calls_ok
      cs hcs real x)
  · exact rest g tail w hw

/-- **D1167 `SingleFaultOrder` (Row 302)**: full `FaultOrder` (`ErrorOrder` + universal
`CallArgs @FaultArg`) on all 9 register-offset load and store forms. -/
theorem checkedSingleFaultOrder :
    ∀ f ∈ formsRegLoadStore, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    fo_cons Forms.LoadStore.LdrReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrbReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrhReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrsbReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrshReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.LdrswReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regLoad _ _ _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.StrReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regStore _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.StrbReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regStore _ _ _ _ _ _)) <|
    fo_cons Forms.LoadStore.StrhReg.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_regDecode _ _ _ (eo_regStore _ _ _ _ _ _)) <|
    (fun _ h => nomatch h)

theorem eo_btiCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ x, ErrorOrder (E.prog x)) :
    ∀ cs ∈ Impl.BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] x,
      ErrorOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl ⟨rfl, eo_bumps ks (h x)⟩
  · exact .inl ⟨rfl, eo_bumps ks ⟨.inl ⟨fun _ h => h, fun _ => h x⟩, h x⟩⟩

private theorem eo_wbOverlapST (b ov : Bool) {k : Bool → Prog} (h : ∀ u, ErrorOrder (k u)) :
    ErrorOrder (wbOverlapST b ov k) := by
  unfold wbOverlapST
  split
  · intro v
    dsimp only
    split
    · exact eo_eodW b (h false)
    · exact eo_eodW b (by unfold nopProg; trivial)
    · exact eo_eodW b (by unfold undefProg; trivial)
    · exact eo_eodW b (h true)
  · exact eo_eodW b (h false)


private theorem eo_wbOverlapLD (b ov : Bool) {k : Bool → Bool → Prog}
    (h : ∀ w u, ErrorOrder (k w u)) : ErrorOrder (wbOverlapLD b ov k) := by
  unfold wbOverlapLD
  split
  · intro v
    dsimp only
    split
    · exact eo_eodW b trivial
    · exact eo_eodW b trivial
    · exact eo_eodW b (h true true)
    · exact eo_eodW b (h false false)
  · exact eo_eodW b (h true false)

private theorem eo_load (l1 l2 sz reg : Nat) (sg : Bool) (rn rt : BitVec 5)
    (off : BitVec 64) (post wb unk tc : Bool) :
    ErrorOrder (loadProg l1 l2 sz reg sg rn rt off post wb unk tc) := by
  unfold loadProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  refine .inl ⟨fun _ h => h, fun d => ?_⟩
  exact errorOrder_of_calls_raises (setX_quiet _ _ (wbTail_quiet _ _ _ _)).1
    (setX_quiet _ _ (wbTail_quiet _ _ _ _)).2

private theorem eo_store (l1 l2 sz : Nat) (rn rt : BitVec 5)
    (off : BitVec 64) (post wb unk data tc : Bool) :
    ErrorOrder (storeProg l1 l2 sz rn rt off post wb unk data tc) := by
  unfold storeProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  apply eo_storeData
  intro d
  refine .inl ⟨fun _ h => h, fun _ => ?_⟩
  exact errorOrder_of_calls_raises (wbTail_quiet _ _ _ _).1 (wbTail_quiet _ _ _ _).2

open IsaWitness.Forms.Impl.Forms.LoadStore

private theorem unsignedLoad (sz reg : Nat) (sg : Bool) (rn rt : BitVec 5) (off : BitVec 64) :
    ErrorOrder (loadUProg sz reg sg rn rt off) :=
  eo_load 4463 4464 sz reg sg rn rt off false false false (rn.toNat != 31)

private theorem unsignedStore (sz : Nat) (rn rt : BitVec 5) (off : BitVec 64) :
    ErrorOrder (storeUProg sz rn rt off) :=
  eo_store 4463 4464 sz rn rt off false false false false (rn.toNat != 31)

def formsImmediate : List Form := [LdrImmPost.form, LdrImmPre.form, LdrbImmPost.form,
    LdrbImmPre.form, LdrhImmPost.form, LdrhImmPre.form, LdrsbImmPost.form, LdrsbImmPre.form,
    LdrshImmPost.form, LdrshImmPre.form, LdrswImmPost.form, LdrswImmPre.form, StrImmPost.form,
    StrImmPre.form, StrbImmPost.form, StrbImmPre.form, StrhImmPost.form, StrhImmPre.form,
    LdrImmU.form, LdrbImmU.form, LdrhImmU.form, LdrsbImmU.form, LdrshImmU.form, LdrswImmU.form,
    StrImmU.form, StrbImmU.form, StrhImmU.form, Ldur.form, Ldurb.form, Ldurh.form, Ldursb.form,
    Ldursh.form, Ldursw.form, Stur.form, Sturb.form, Sturh.form, Ldtr.form, Ldtrb.form,
    Ldtrh.form, Ldtrsb.form, Ldtrsh.form, Ldtrsw.form, Sttr.form, Sttrb.form, Sttrh.form]

set_option maxHeartbeats 1800000 in
theorem checkedImmediate :
    ∀ f ∈ formsImmediate, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    fo_cons LdrImmPost.data rfl (by decide)
      (eo_eodCases LdrImmPost.D _ [4465, 4466, 4467] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrImmPre.data rfl (by decide)
      (eo_eodCases LdrImmPre.D _ [4468, 4469, 4470] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrbImmPost.data rfl (by decide)
      (eo_eodCases LdrbImmPost.D _ [4474, 4475, 4476] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrbImmPre.data rfl (by decide)
      (eo_eodCases LdrbImmPre.D _ [4477, 4478, 4479] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrhImmPost.data rfl (by decide)
      (eo_eodCases LdrhImmPost.D _ [4483, 4484, 4485] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrhImmPre.data rfl (by decide)
      (eo_eodCases LdrhImmPre.D _ [4486, 4487, 4488] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrsbImmPost.data rfl (by decide)
      (eo_eodCases LdrsbImmPost.D _ [4492, 4493, 4494] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrsbImmPre.data rfl (by decide)
      (eo_eodCases LdrsbImmPre.D _ [4495, 4496, 4497] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrshImmPost.data rfl (by decide)
      (eo_eodCases LdrshImmPost.D _ [4501, 4502, 4503] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrshImmPre.data rfl (by decide)
      (eo_eodCases LdrshImmPre.D _ [4504, 4505, 4506] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrswImmPost.data rfl (by decide)
      (eo_eodCases LdrswImmPost.D _ [4510, 4511, 4512] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrswImmPre.data rfl (by decide)
      (eo_eodCases LdrswImmPre.D _ [4513, 4514, 4515] fun _ _ => eo_wbOverlapLD _ _ fun _ _ =>
          eo_load _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons StrImmPost.data rfl (by decide)
      (eo_eodCases StrImmPost.D _ [4519, 4520, 4521] fun _ _ => eo_wbOverlapST _ _ fun _ =>
          eo_store _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons StrImmPre.data rfl (by decide)
      (eo_eodCases StrImmPre.D _ [4522, 4523, 4524] fun _ _ => eo_wbOverlapST _ _ fun _ =>
          eo_store _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons StrbImmPost.data rfl (by decide)
      (eo_eodCases StrbImmPost.D _ [4528, 4529, 4530] fun _ _ => eo_wbOverlapST _ _ fun _ =>
          eo_store _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons StrbImmPre.data rfl (by decide)
      (eo_eodCases StrbImmPre.D _ [4531, 4532, 4533] fun _ _ => eo_wbOverlapST _ _ fun _ =>
          eo_store _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons StrhImmPost.data rfl (by decide)
      (eo_eodCases StrhImmPost.D _ [4537, 4538, 4539] fun _ _ => eo_wbOverlapST _ _ fun _ =>
          eo_store _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons StrhImmPre.data rfl (by decide)
      (eo_eodCases StrhImmPre.D _ [4540, 4541, 4542] fun _ _ => eo_wbOverlapST _ _ fun _ =>
          eo_store _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons LdrImmU.data rfl (by decide)
      (eo_btiCases LdrImmU.execSpec _ [4471, 4472, 4473] fun _ => unsignedLoad _ _ _ _ _ _) <|
    fo_cons LdrbImmU.data rfl (by decide)
      (eo_btiCases LdrbImmU.execSpec _ [4480, 4481, 4482] fun _ => unsignedLoad _ _ _ _ _ _) <|
    fo_cons LdrhImmU.data rfl (by decide)
      (eo_btiCases LdrhImmU.execSpec _ [4489, 4490, 4491] fun _ => unsignedLoad _ _ _ _ _ _) <|
    fo_cons LdrsbImmU.data rfl (by decide)
      (eo_btiCases LdrsbImmU.execSpec _ [4498, 4499, 4500] fun _ => unsignedLoad _ _ _ _ _ _) <|
    fo_cons LdrshImmU.data rfl (by decide)
      (eo_btiCases LdrshImmU.execSpec _ [4507, 4508, 4509] fun _ => unsignedLoad _ _ _ _ _ _) <|
    fo_cons LdrswImmU.data rfl (by decide)
      (eo_btiCases LdrswImmU.execSpec _ [4516, 4517, 4518] fun _ => unsignedLoad _ _ _ _ _ _) <|
    fo_cons StrImmU.data rfl (by decide)
      (eo_btiCases StrImmU.execSpec _ [4525, 4526, 4527] fun _ => unsignedStore _ _ _ _) <|
    fo_cons StrbImmU.data rfl (by decide)
      (eo_btiCases StrbImmU.execSpec _ [4534, 4535, 4536] fun _ => unsignedStore _ _ _ _) <|
    fo_cons StrhImmU.data rfl (by decide)
      (eo_btiCases StrhImmU.execSpec _ [4543, 4544, 4545] fun _ => unsignedStore _ _ _ _) <|
    fo_cons Ldur.data rfl (by decide)
      (eo_eodCases Ldur.D _ [4616, 4617, 4618] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load _
          _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldurb.data rfl (by decide)
      (eo_eodCases Ldurb.D _ [4619, 4620, 4621] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldurh.data rfl (by decide)
      (eo_eodCases Ldurh.D _ [4622, 4623, 4624] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldursb.data rfl (by decide)
      (eo_eodCases Ldursb.D _ [4625, 4626, 4627] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldursh.data rfl (by decide)
      (eo_eodCases Ldursh.D _ [4628, 4629, 4630] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldursw.data rfl (by decide)
      (eo_eodCases Ldursw.D _ [4631, 4632, 4633] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          _ _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Stur.data rfl (by decide)
      (eo_eodCases Stur.D _ [4637, 4638, 4639] fun _ _ => eo_wbOverlapST _ _ fun _ => eo_store _
          _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Sturb.data rfl (by decide)
      (eo_eodCases Sturb.D _ [4640, 4641, 4642] fun _ _ => eo_wbOverlapST _ _ fun _ => eo_store _
          _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Sturh.data rfl (by decide)
      (eo_eodCases Sturh.D _ [4643, 4644, 4645] fun _ _ => eo_wbOverlapST _ _ fun _ => eo_store _
          _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldtr.data rfl (by decide)
      (eo_eodCases Ldtr.D _ [4585, 4586, 4587] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          4584 1676 _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldtrb.data rfl (by decide)
      (eo_eodCases Ldtrb.D _ [(4587 + 1), 4589, 4590] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          4584 1676 _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldtrh.data rfl (by decide)
      (eo_eodCases Ldtrh.D _ [4591, 4592, 4593] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          4584 1676 _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldtrsb.data rfl (by decide)
      (eo_eodCases Ldtrsb.D _ [4594, 4595, 4596] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          4584 1676 _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldtrsh.data rfl (by decide)
      (eo_eodCases Ldtrsh.D _ [4597, 4598, 4599] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          4584 1676 _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Ldtrsw.data rfl (by decide)
      (eo_eodCases Ldtrsw.D _ [4600, 4601, 4602] fun _ _ => eo_wbOverlapLD _ _ fun _ _ => eo_load
          4584 1676 _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Sttr.data rfl (by decide)
      (eo_eodCases Sttr.D _ [4603, 4604, 4605] fun _ _ => eo_wbOverlapST _ _ fun _ => eo_store
          4584 1676 _ _ _ _ _ _ _ _ _) <|
    fo_cons Sttrb.data rfl (by decide)
      (eo_eodCases Sttrb.D _ [4606, 4607, 4608] fun _ _ => eo_wbOverlapST _ _ fun _ => eo_store
          4584 1676 _ _ _ _ _ _ _ _ _) <|
    fo_cons Sttrh.data rfl (by decide)
      (eo_eodCases Sttrh.D _ [4609, 4610, 4611] fun _ _ => eo_wbOverlapST _ _ fun _ => eo_store
          4584 1676 _ _ _ _ _ _ _ _ _) <|
    fun _ h => nomatch h

end CertiFFI.Card.Execution.Release.Export.SingleFaultOrder
