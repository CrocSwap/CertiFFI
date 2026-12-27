/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP1

/-! # User D1167: Full `FaultOrder` on all 11 GPR Pair Load/Store forms (Row 291) -/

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

namespace CertiFFI.Card.Execution.Release.Export.PairFaultOrder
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

private theorem speTail_quiet : speTail.Calls [] ∧ speTail.Raises [] :=
  ⟨.test (.setRegs .done) .done, .test (.setRegs .done) .done⟩

private theorem setX_quiet (r : BitVec 5) (v : BitVec 64) {k : Prog}
    (hk : k.Calls [] ∧ k.Raises []) : (setX r v k).Calls [] ∧ (setX r v k).Raises [] :=
  ⟨.setRegs hk.1, .setRegs hk.2⟩

private theorem setBase_quiet (r : BitVec 5) (v : BitVec 64) {k : Prog}
    (hk : k.Calls [] ∧ k.Raises []) : (setBase r v k).Calls [] ∧ (setBase r v k).Raises [] := by
  unfold setBase
  split
  · exact ⟨.setRegs hk.1, .setRegs hk.2⟩
  · exact setX_quiet r v hk

private theorem wbTail_quiet (rn : BitVec 5) (wb wbU : Bool) (addr : BitVec 64) :
    (wbTail rn wb wbU addr).Calls [] ∧ (wbTail rn wb wbU addr).Raises [] := by
  unfold wbTail
  split
  · split
    · exact ⟨.choose fun _ => (setBase_quiet rn _ speTail_quiet).1,
        .choose fun _ => (setBase_quiet rn _ speTail_quiet).2⟩
    · exact setBase_quiet rn addr speTail_quiet
  · exact speTail_quiet

private theorem setPair_quiet (dsz : Nat) (sg rtU : Bool) (rt rt2 : BitVec 5)
    (d1 d2 : BitVec dsz) {k : Prog} (hk : k.Calls [] ∧ k.Raises []) :
    (setPair dsz sg rtU rt rt2 d1 d2 k).Calls [] ∧
    (setPair dsz sg rtU rt rt2 d1 d2 k).Raises [] := by
  unfold setPair
  split
  · exact ⟨.choose fun _ => .choose fun _ => (setX_quiet rt _ (setX_quiet rt2 _ hk)).1,
      .choose fun _ => .choose fun _ => (setX_quiet rt _ (setX_quiet rt2 _ hk)).2⟩
  · exact setX_quiet rt _ (setX_quiet rt2 _ hk)

private theorem eo_accGPR (op : MemOp) (na unpriv tc : Bool)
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

private theorem eo_bigEnd {k : Bool → Prog} (h : ∀ b, ErrorOrder (k b)) :
    ErrorOrder (bigEndProg k) := by
  unfold bigEndProg
  exact fun b => h b

private theorem eo_bumps (ks : List Nat) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons _ _ ih => exact ih

private theorem eo_eodW (b : Bool) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.EodCases.eodW b p) := by
  cases b
  · exact hp
  · exact ⟨.inl ⟨fun _ h => h, fun _ => hp⟩, hp⟩

private theorem eo_eodCases {F : Type} (D : Bool → F → Prog) (see : Int) (ks : List Nat)
    (h : ∀ b x, ErrorOrder (D b x)) :
    ∀ cs ∈ Impl.EodCases.cases D see ks, ∀ (real : Type) [SailReal real] x,
      ErrorOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.EodCases.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl ⟨rfl, eo_bumps ks (h false x)⟩
  · exact .inl ⟨rfl, eo_bumps ks (h true x)⟩

private theorem eo_ldpOverlap (b ov : Bool) {k : Bool → Prog} (h : ∀ u, ErrorOrder (k u)) :
    ErrorOrder (ldpOverlap b ov k) := by
  unfold ldpOverlap
  split
  · intro v
    dsimp only
    split
    · exact eo_eodW b (by unfold nopProg; trivial)
    · exact eo_eodW b (by unfold undefProg; trivial)
    · exact eo_eodW b (h true)
  · exact eo_eodW b (h false)

private theorem eo_pairOverlapLD (b ovWB ovLDP wb0 : Bool) {k : Bool → Bool → Bool → Prog}
    (h : ∀ a c d, ErrorOrder (k a c d)) :
    ErrorOrder (pairOverlapLD b ovWB ovLDP wb0 k) := by
  unfold pairOverlapLD
  split
  · intro v
    dsimp only
    split
    · exact eo_eodW b (by unfold nopProg; trivial)
    · exact eo_eodW b (by unfold undefProg; trivial)
    · exact eo_ldpOverlap b ovLDP fun u => h u true wb0
    · exact eo_ldpOverlap b ovLDP fun u => h u false false
  · exact eo_ldpOverlap b ovLDP fun u => h u false wb0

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

private theorem eo_pairLoad (dsz : Nat) (sg : Bool) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (post wb wbU rtU tc : Bool) :
    ErrorOrder (pairLoadProg dsz sg rn rt rt2 off post wb wbU rtU tc) := by
  unfold pairLoadProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  refine ⟨?_, ?_⟩
  · refine .inl ⟨fun _ h => h, fun full => eo_bigEnd fun be => ?_⟩
    exact errorOrder_of_calls_raises
      (setPair_quiet dsz sg rtU rt rt2 _ _ (wbTail_quiet rn wb wbU (base + off))).1
      (setPair_quiet dsz sg rtU rt rt2 _ _ (wbTail_quiet rn wb wbU (base + off))).2
  · refine .inl ⟨fun _ h => h, fun d1 => .inl ⟨fun _ h => h, fun d2 => ?_⟩⟩
    exact errorOrder_of_calls_raises
      (setPair_quiet dsz sg rtU rt rt2 _ _ (wbTail_quiet rn wb wbU (base + off))).1
      (setPair_quiet dsz sg rtU rt rt2 _ _ (wbTail_quiet rn wb wbU (base + off))).2

private theorem eo_pairLoadNA (dsz : Nat) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (rtU tc : Bool) :
    ErrorOrder (pairLoadNAProg dsz rn rt rt2 off rtU tc) := by
  unfold pairLoadNAProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  refine ⟨?_, ?_⟩
  · refine .inl ⟨fun _ h => h, fun full => eo_bigEnd fun be => ?_⟩
    exact errorOrder_of_calls_raises
      (setPair_quiet dsz false rtU rt rt2 _ _ speTail_quiet).1
      (setPair_quiet dsz false rtU rt rt2 _ _ speTail_quiet).2
  · refine .inl ⟨fun _ h => h, fun d1 => .inl ⟨fun _ h => h, fun d2 => ?_⟩⟩
    exact errorOrder_of_calls_raises
      (setPair_quiet dsz false rtU rt rt2 _ _ speTail_quiet).1
      (setPair_quiet dsz false rtU rt rt2 _ _ speTail_quiet).2

private theorem eo_pairStore (dsz : Nat) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (post wb wbU rtU tc : Bool) :
    ErrorOrder (pairStoreProg dsz rn rt rt2 off post wb wbU rtU tc) := by
  unfold pairStoreProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  apply eo_storeData
  intro d1
  apply eo_storeData
  intro d2
  refine ⟨?_, ?_⟩
  · exact eo_bigEnd fun be => .inl ⟨fun _ h => h, fun _ =>
      errorOrder_of_calls_raises (wbTail_quiet rn wb wbU (base + off)).1
        (wbTail_quiet rn wb wbU (base + off)).2⟩
  · exact .inl ⟨fun _ h => h, fun _ => .inl ⟨fun _ h => h, fun _ =>
      errorOrder_of_calls_raises (wbTail_quiet rn wb wbU (base + off)).1
        (wbTail_quiet rn wb wbU (base + off)).2⟩⟩

private theorem eo_pairStoreNA (dsz : Nat) (rn rt rt2 : BitVec 5) (off : BitVec 64)
    (rtU tc : Bool) :
    ErrorOrder (pairStoreNAProg dsz rn rt rt2 off rtU tc) := by
  unfold pairStoreNAProg
  apply eo_accGPR
  intro acc
  apply eo_base
  intro base
  apply eo_storeData
  intro d1
  apply eo_storeData
  intro d2
  exact .inl ⟨fun _ h => h, fun _ => .inl ⟨fun _ h => h, fun _ =>
    errorOrder_of_calls_raises speTail_quiet.1 speTail_quiet.2⟩⟩

/-- All 11 GPR pair load and store forms (LDNP, LDP offset/pre/post, LDPSW offset/pre/post,
STNP, STP offset/pre/post). -/
def formsGprPair : List Form :=
  [ Forms.LoadStore.Ldnp.form, Forms.LoadStore.LdpOffset.form, Forms.LoadStore.LdpPre.form,
    Forms.LoadStore.LdpPost.form, Forms.LoadStore.LdpswOffset.form, Forms.LoadStore.LdpswPre.form,
    Forms.LoadStore.LdpswPost.form, Forms.LoadStore.Stnp.form, Forms.LoadStore.StpOffset.form,
    Forms.LoadStore.StpPre.form, Forms.LoadStore.StpPost.form ]

private theorem fo_cons {f : Form} (d : FormData f) {fs : List Form}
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

/-- **D1167 `PairFaultOrder` (Row 291)**: full `FaultOrder` (`ErrorOrder` + universal
`CallArgs @FaultArg`) on all 11 GPR pair load and store forms. -/
theorem checkedPairFaultOrder :
    ∀ f ∈ formsGprPair, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    fo_cons Forms.LoadStore.Ldnp.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_ldpOverlap _ _ fun _ =>
        eo_pairLoadNA _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.LdpOffset.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_pairOverlapLD _ _ _ _ fun _ _ _ =>
        eo_pairLoad _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.LdpPre.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_pairOverlapLD _ _ _ _ fun _ _ _ =>
        eo_pairLoad _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.LdpPost.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_pairOverlapLD _ _ _ _ fun _ _ _ =>
        eo_pairLoad _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.LdpswOffset.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_pairOverlapLD _ _ _ _ fun _ _ _ =>
        eo_pairLoad _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.LdpswPre.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_pairOverlapLD _ _ _ _ fun _ _ _ =>
        eo_pairLoad _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.LdpswPost.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_pairOverlapLD _ _ _ _ fun _ _ _ =>
        eo_pairLoad _ _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.Stnp.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_ldpOverlap _ _ fun _ =>
        eo_pairStoreNA _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.StpOffset.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_wbOverlapST _ _ fun _ =>
        eo_pairStore _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.StpPre.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_wbOverlapST _ _ fun _ =>
        eo_pairStore _ _ _ _ _ _ _ _ _ _) <|
    fo_cons Forms.LoadStore.StpPost.data rfl (by decide)
      (eo_eodCases _ _ [] fun _ _ => eo_wbOverlapST _ _ fun _ =>
        eo_pairStore _ _ _ _ _ _ _ _ _ _) <|
    (fun _ h => nomatch h)

end CertiFFI.Card.Execution.Release.Export.PairFaultOrder
