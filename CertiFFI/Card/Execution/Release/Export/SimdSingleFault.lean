/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Faults
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP1

/-! # User D1167: Full `FaultOrder` on all 10 Vector Single-Register Load/Store forms (Row 314) -/

open IsaWitness.Release.Export.Faults (FaultArg FaultOrder)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open CertiFFI.Card.Execution.Release.Export.Faults

namespace CertiFFI.Card.Execution.Release.Export.SimdSingleFault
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

private theorem eo_of_quiet {p : Prog} (hc : p.Calls []) (hr : p.Raises []) : ErrorOrder p :=
  errorOrder_of_calls_raises hc hr

private theorem eo_then_quiet {a b : Prog} (ha : a.Calls [] ∧ a.Raises [])
    (hb : b.Calls [] ∧ b.Raises []) : (a.thenProg b).Calls [] ∧ (a.thenProg b).Raises [] :=
  ⟨thenProg_calls ha.1 hb.1, thenProg_raises ha.2 hb.2⟩

private theorem eo_writeV_quiet {n : Nat} (i : Fin 32) (v : Regs → BitVec n) :
    (Impl.SimdReg.writeV i v).Calls [] ∧ (Impl.SimdReg.writeV i v).Raises [] := by
  have hc : ControlClosed (fun p => p.Calls []) :=
    { test := fun h g => .test h g, bump := fun h => .bump h }
  have hr : ControlClosed (fun p => p.Raises []) :=
    { test := fun h g => .test h g, bump := fun h => .bump h }
  refine ⟨?_, ?_⟩
  · unfold Impl.SimdReg.writeV
    exact .test (lengthSetup hc true (askEnabled hc fun _ => .choose fun _ => .setRegs .done))
      (lengthSetup hc false (askEnabled hc fun _ => .choose fun _ => .setRegs .done))
  · unfold Impl.SimdReg.writeV
    exact .test (lengthSetup hr true (askEnabled hr fun _ => .choose fun _ => .setRegs .done))
      (lengthSetup hr false (askEnabled hr fun _ => .choose fun _ => .setRegs .done))

private theorem eo_vectorPairExit_quiet (mode : VectorPairAddressing) (rn : BitVec 5)
    (addr : BitVec 64) :
    (vectorPairExit mode rn addr).Calls [] ∧ (vectorPairExit mode rn addr).Raises [] := by
  unfold vectorPairExit
  split
  · split <;> exact ⟨.setRegs speSIMDFPTail_quiet.1, .setRegs speSIMDFPTail_quiet.2⟩
  · exact speSIMDFPTail_quiet

private theorem eo_accASIMD (op : MemOp) (unpriv tagchecked : Bool)
    {k : AccessDescriptor → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (Std.Mem.accASIMDProg op unpriv tagchecked k) := by
  unfold Std.Mem.accASIMDProg
  exact fun _ _ => h _

private theorem eo_base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (baseProg rn k) := by
  unfold baseProg
  split
  · exact ⟨.inl ⟨fun _ h => h, fun _ => h⟩, h⟩
  · exact h

private theorem eo_vectorMemBase (first second : Nat) (op : MemOp) (rn : BitVec 5)
    (tagchecked : Bool) (adj : AccessDescriptor → AccessDescriptor)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, ErrorOrder (k a b)) :
    ErrorOrder (vectorMemoryBaseProg first second op rn tagchecked adj k) := by
  unfold vectorMemoryBaseProg
  exact eo_accASIMD op false tagchecked fun a => eo_base rn fun b => h (adj a) b

private theorem eo_closed : ControlClosed ErrorOrder where
  test h g := And.intro h g
  bump h := h

private theorem eo_fpen {p : Prog} (h : ErrorOrder p) : ErrorOrder (Impl.SimdAccess.checkFpen p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen eo_closed h
    (fun _ => .inl ⟨fun _ h => h, fun _ => trivial⟩) trivial

private theorem eo_loadVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (hk : k.Calls [] ∧ k.Raises []) :
    ErrorOrder (loadVectorThen size rt addr acc k) := by
  unfold loadVectorThen
  refine .inl ⟨fun _ h => h, fun v => ?_⟩
  have hq := eo_then_quiet (eo_writeV_quiet rt (fun _ => v)) hk
  exact eo_of_quiet hq.1 hq.2

private theorem eo_storeVectorThen (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) {k : Prog} (hk : ErrorOrder k) :
    ErrorOrder (storeVectorThen size rt addr acc k) := by
  unfold storeVectorThen
  exact fun _ => .inl ⟨fun _ h => h, fun _ => hk⟩

private theorem eo_loadVector (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) : ErrorOrder (loadVector size rt addr acc) :=
  eo_loadVectorThen size rt addr acc speSIMDFPTail_quiet

private theorem eo_storeVector (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) : ErrorOrder (storeVector size rt addr acc) :=
  eo_storeVectorThen size rt addr acc errorOrder_speSIMDFPTail

private theorem eo_bumps (ks : List Nat) {p : Prog} (hp : ErrorOrder p) :
    ErrorOrder (Impl.BtiStep.bumps ks p) := by
  induction ks with
  | nil => exact hp
  | cons _ _ ih => exact ih

private theorem eo_btiCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ x, ErrorOrder (E.prog x)) :
    ∀ cs ∈ Impl.BtiStep.cases E see ks, ∀ (real : Type) [SailReal real] x,
      ErrorOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl ⟨rfl, eo_bumps ks (h x)⟩
  · exact .inl ⟨rfl, eo_bumps ks ⟨.inl ⟨fun _ h => h, fun _ => h x⟩, h x⟩⟩

/-- All 10 vector single-register load and store forms (register-offset, unsigned-immediate,
pre/post-indexed, unscaled, literal, ordered). -/
def formsSimdSingle : List Form :=
  [ Forms.SimdFpRegister.Ldr.form, Forms.SimdFpRegister.Str.form,
    Forms.SimdFpUnsigned.Ldr.form, Forms.SimdFpUnsigned.Str.form,
    Forms.SimdFpImmediate.LdrPost.form, Forms.SimdFpImmediate.LdrPre.form,
    Forms.SimdFpImmediate.Ldur.form, Forms.SimdFpImmediate.StrPost.form,
    Forms.SimdFpImmediate.StrPre.form, Forms.SimdFpImmediate.Stur.form ]

private theorem eo_simdSingle_data {f : Form} (d : FormData f) {fs : List Form}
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

private theorem eo_regProg (load : Bool) (rn rm rt : BitVec 5) (opt : BitVec 3) (sc : BitVec 1)
    (sz : Option VectorTransferSize) :
    ErrorOrder (Forms.SimdFpRegister.registerProg load rn rm rt opt sc sz) := by
  unfold Forms.SimdFpRegister.registerProg
  cases sz with
  | none => trivial
  | some w =>
    by_cases bad : Forms.SimdFpRegister.optionInvalid opt = true
    · simp only [bad]; trivial
    · simp only [bad]
      unfold registerVectorProg vectorImmediatePrefix
      intro offset
      apply eo_bumps
      apply eo_fpen
      apply eo_vectorMemBase
      intro a b
      cases load
      · exact eo_storeVector w _ (b + offset) a
      · exact eo_loadVector w _ (b + offset) a

private theorem eo_immProg (mode : VectorImmediateMode) (load : Bool) (rt rn : BitVec 5)
    (imm : BitVec 9) (sz : Option VectorTransferSize) :
    ErrorOrder (Forms.SimdFpImmediate.immediateProg mode load rt rn imm sz) := by
  unfold Forms.SimdFpImmediate.immediateProg
  cases sz with
  | none => trivial
  | some w =>
    unfold signedVectorProg vectorImmediatePrefix
    apply eo_fpen
    apply eo_vectorMemBase
    intro a b
    cases load
    · exact eo_storeVectorThen w _ _ a
        (eo_of_quiet (eo_vectorPairExit_quiet mode.addressing rn _).1
          (eo_vectorPairExit_quiet mode.addressing rn _).2)
    · exact eo_loadVectorThen w _ _ a (eo_vectorPairExit_quiet mode.addressing rn _)

private theorem fo_peek {α : Type} {f : Regs → α} {k : α → Prog}
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (.peek f k) :=
  ⟨fun v => (h v).1, fun _ v => (h v).2 _⟩

private theorem fo_quiet {p : Prog} (h : p.Calls [] ∧ p.Raises []) : FaultOrder p :=
  ⟨eo_of_quiet h.1 h.2, callArgs_of_noTake (by decide) h.1⟩

private theorem fo_loadVector (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) : FaultOrder (loadVector size rt addr acc) := by
  unfold loadVector loadVectorThen
  refine IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) fun v => ?_
  exact fo_quiet (eo_then_quiet (eo_writeV_quiet rt (fun _ => v)) speSIMDFPTail_quiet)

private theorem fo_storeVector (size : VectorTransferSize) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) : FaultOrder (storeVector size rt addr acc) := by
  unfold storeVector storeVectorThen
  apply fo_peek
  intro _
  exact IsaWitness.Release.Export.Faults.FaultOrder.call (fun _ h => h) (fun _ => trivial) fun _ => fo_quiet speSIMDFPTail_quiet

private theorem fo_base (rn : BitVec 5) {k : BitVec 64 → Prog} (h : ∀ a, FaultOrder (k a)) :
    FaultOrder (baseProg rn k) := by
  refine ⟨eo_base rn (fun a => (h a).1), ?_⟩
  unfold baseProg
  split
  · exact fun _ => ⟨⟨fun _ _ => trivial, fun _ a => (h a).2 _⟩, fun a => (h a).2 _⟩
  · exact fun _ a => (h a).2 _

private theorem fo_acc (op : MemOp) (tc : Bool) {k : AccessDescriptor → Prog}
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (Std.Mem.accASIMDProg op false tc k) := by
  unfold Std.Mem.accASIMDProg
  apply IsaWitness.Release.Export.Faults.FaultOrder.choice
  intro v
  exact fo_peek (f := Std.Mem.accASIMD0 op false tc v) h

private theorem fo_ordered (size : VectorTransferSize) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) (offset : BitVec 64) : FaultOrder (orderedVectorProg size load rn rt offset) := by
  unfold orderedVectorProg
  apply IsaWitness.Release.Export.Faults.FaultOrder.adv
  unfold vectorMemoryBaseProg
  apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bump
  apply IsaWitness.Release.Export.Faults.FaultOrder.closed.bump
  apply fo_acc
  intro a
  apply fo_base
  intro b
  split
  · exact fo_loadVector _ _ _ _
  · exact fo_storeVector _ _ _ _

theorem checkedSimdSingleFault :
    ∀ f ∈ formsSimdSingle, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    eo_simdSingle_data Forms.SimdFpRegister.Ldr.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_regProg true _ _ _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpRegister.Str.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_regProg false _ _ _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpUnsigned.Ldr.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => by
        dsimp only [Forms.SimdFpUnsigned.Ldr.exec]
        unfold Forms.SimdFpUnsigned.Ldr.program
        split
        · trivial
        · unfold ldrVectorUProg vectorUnsignedPrefix vectorImmediatePrefix
          exact eo_fpen (eo_vectorMemBase _ _ _ _ _ _ fun a b => eo_loadVector _ _ _ a)) <|
    eo_simdSingle_data Forms.SimdFpUnsigned.Str.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => by
        dsimp only [Forms.SimdFpUnsigned.Str.exec]
        unfold Forms.SimdFpUnsigned.Str.program
        split
        · trivial
        · unfold strVectorUProg vectorUnsignedPrefix vectorImmediatePrefix
          exact eo_fpen (eo_vectorMemBase _ _ _ _ _ _ fun a b => eo_storeVector _ _ _ a)) <|
    eo_simdSingle_data Forms.SimdFpImmediate.LdrPost.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .postIndexed true _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.LdrPre.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .preIndexed true _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.Ldur.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .unscaled true _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.StrPost.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .postIndexed false _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.StrPre.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .preIndexed false _ _ _ _) <|
    eo_simdSingle_data Forms.SimdFpImmediate.Stur.data rfl (by decide)
      (eo_btiCases _ _ [] fun x => eo_immProg .unscaled false _ _ _ _) <|
    (fun _ h => nomatch h)

open IsaWitness.Forms.Impl.Forms.SimdFpPair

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

private theorem vectorPrefix (mode : VectorPairAddressing) (op : MemOp) (rn : BitVec 5)
    {k : AccessDescriptor → BitVec 64 → Prog} (h : ∀ a b, ErrorOrder (k a b)) :
    ErrorOrder (pairPrefix mode op rn k) :=
  eo_fpen (eo_bumps _ (eo_accASIMD _ _ _ fun a => eo_base rn (h a)))

private theorem vectorLoad (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (off : BitVec 64) (unk : Bool) :
    ErrorOrder (ldrVectorPairProg mode size rn rt rt2 off unk) := by
  unfold ldrVectorPairProg
  apply vectorPrefix
  intro a addr
  unfold readVectorPair
  refine .inl ⟨fun _ h => h, fun left => .inl ⟨fun _ h => h, fun right => ?_⟩⟩
  have both (v w : BitVec size.transfer.bits) :
      ErrorOrder (writeVectorPair rt rt2 v w (vectorPairExit mode rn (addr + off))) := by
    have q := eo_then_quiet (eo_writeV_quiet rt (fun _ => v))
      (eo_then_quiet (eo_writeV_quiet rt2 (fun _ => w)) (eo_vectorPairExit_quiet mode rn (addr +
          off)))
    exact eo_of_quiet q.1 q.2
  unfold pairUnknown
  split
  · exact fun v => both v
  · exact both left right

private theorem vectorStore (mode : VectorPairAddressing) (size : VectorPairSize) (rn : BitVec 5)
    (rt rt2 : Fin 32) (off : BitVec 64) :
    ErrorOrder (strVectorPairProg mode size rn rt rt2 off) := by
  unfold strVectorPairProg
  apply vectorPrefix
  intro a addr
  unfold storeVectorPair
  intro _ _
  have q := eo_vectorPairExit_quiet mode rn (addr + off)
  exact .inl ⟨fun _ h => h, fun _ => .inl ⟨fun _ h => h, fun _ => eo_of_quiet q.1 q.2⟩⟩

private theorem vectorPairDecode (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5)
    (imm : BitVec 7) (opc : BitVec 2) (bti : Bool) :
    ErrorOrder (pairDecodeProg mode rn rt rt2 imm opc bti) := by
  unfold pairDecodeProg
  split
  · exact eo_eodW bti trivial
  · rename_i size _
    have branch (act : PairAction) : ErrorOrder (match act with
      | .transfer u => Impl.EodCases.eodW bti (ldrVectorPairProg mode size rn (pairRegister rt)
          (pairRegister rt2) (pairOffset size imm) u)
      | .undefined => Impl.EodCases.eodW bti (.raise fun _ => .Error_Undefined ())
      | .stop => Impl.EodCases.eodW bti (.raise fun _ => .Error_ExceptionTaken ())) := by
      cases act
      · exact eo_eodW bti (vectorLoad _ _ _ _ _ _ _)
      · exact eo_eodW bti trivial
      · exact eo_eodW bti trivial
    unfold Impl.LdstKit.pairOverlap
    split
    · exact fun v => branch (pairAction v)
    · exact branch (.transfer false)

def pairForms : List Form := [Ldnp.form, Stnp.form, LdpOffset.form, LdpPost.form, LdpPre.form,
    StpOffset.form, StpPost.form, StpPre.form]

theorem checkedSimdPairFault :
    ∀ f ∈ pairForms, ∀ w : FormWitness f, fullInventory f = some w →
      CallKind.takeException ∉ w.effects.calls ∧
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    eo_simdSingle_data Ldnp.data rfl (by decide)
      (eo_eodCases Ldnp.program _ [] fun _ _ => vectorPairDecode _ _ _ _ _ _ _) <|
    eo_simdSingle_data Stnp.data rfl (by decide)
      (eo_btiCases Stnp.exec _ [] fun v => by
        change ErrorOrder (Stnp.program v)
        unfold Stnp.program
        split
        · trivial
        · apply vectorStore) <|
    eo_simdSingle_data LdpOffset.data rfl (by decide)
      (eo_eodCases LdpOffset.program _ [] fun _ _ => vectorPairDecode _ _ _ _ _ _ _) <|
    eo_simdSingle_data LdpPost.data rfl (by decide)
      (eo_eodCases LdpPost.program _ [] fun _ _ => vectorPairDecode _ _ _ _ _ _ _) <|
    eo_simdSingle_data LdpPre.data rfl (by decide)
      (eo_eodCases LdpPre.program _ [] fun _ _ => vectorPairDecode _ _ _ _ _ _ _) <|
    eo_simdSingle_data StpOffset.data rfl (by decide)
      (eo_btiCases StpOffset.exec _ [] fun v => by
        change ErrorOrder (StpOffset.program v)
        unfold StpOffset.program
        split
        · trivial
        · apply vectorStore) <|
    eo_simdSingle_data StpPost.data rfl (by decide)
      (eo_btiCases StpPost.exec _ [] fun v => by
        change ErrorOrder (StpPost.program v)
        unfold StpPost.program
        split
        · trivial
        · apply vectorStore) <|
    eo_simdSingle_data StpPre.data rfl (by decide)
      (eo_btiCases StpPre.exec _ [] fun v => by
        change ErrorOrder (StpPre.program v)
        unfold StpPre.program
        split
        · trivial
        · apply vectorStore) <|
    fun _ h => nomatch h


def extraForms : List Form :=
  [Forms.SimdFpLiteral.form, Forms.SimdFpOrdered.Ldapur.form, Forms.SimdFpOrdered.Stlur.form]

theorem extraCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d)
    (hOrd : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x))
    (rest : ∀ g ∈ fs, ∀ w : FormWitness g, fullInventory g = some w →
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)) :
    ∀ g ∈ f :: fs, ∀ w : FormWitness g, fullInventory g = some w →
      ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
    split at hw
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      cases hw
      exact hOrd
    contradiction
  exact rest g tail w hw

theorem checkedExtra : ∀ g ∈ extraForms, ∀ w : FormWitness g, fullInventory g = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  refine
    extraCons Forms.SimdFpLiteral.data rfl ?_ <|
    extraCons Forms.SimdFpOrdered.Ldapur.data rfl ?_ <|
    extraCons Forms.SimdFpOrdered.Stlur.data rfl ?_ <|
    fun _ h => nomatch h
  · apply IsaWitness.Release.Export.Faults.FaultOrder.cases Forms.SimdFpLiteral.exec _ []
    intro v
    change FaultOrder (Forms.SimdFpLiteral.program v)
    unfold Forms.SimdFpLiteral.program
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    · unfold vectorLiteralProg
      apply fo_peek
      intro addr
      apply IsaWitness.Release.Export.Faults.FaultOrder.fpen
      apply fo_acc
      intro acc
      exact fo_loadVector _ _ _ _
  · apply IsaWitness.Release.Export.Faults.FaultOrder.cases Forms.SimdFpOrdered.Ldapur.exec _ []
    intro v
    change FaultOrder (Forms.SimdFpOrdered.Ldapur.program v)
    unfold Forms.SimdFpOrdered.Ldapur.program Forms.SimdFpOrdered.orderedProg
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    · exact fo_ordered _ _ _ _ _
  · apply IsaWitness.Release.Export.Faults.FaultOrder.cases Forms.SimdFpOrdered.Stlur.exec _ []
    intro v
    change FaultOrder (Forms.SimdFpOrdered.Stlur.program v)
    unfold Forms.SimdFpOrdered.Stlur.program Forms.SimdFpOrdered.orderedProg
    split
    · exact IsaWitness.Release.Export.Faults.FaultOrder.fail
    · exact fo_ordered _ _ _ _ _

end CertiFFI.Card.Execution.Release.Export.SimdSingleFault
