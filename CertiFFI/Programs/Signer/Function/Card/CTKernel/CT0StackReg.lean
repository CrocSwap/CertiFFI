/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stack

open IsaWitness.Release.Export.KitL1 (addSubImm_prog logical_cases)
open IsaWitness.Release.Export.KitTwoRunStep (regShape_decodeExecute_spair regShape_run_exact)
open IsaWitness.Release.Export.SvebM1b (RegShape btiCases_shape)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0StackReg
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun IsaWitness.Forms IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (EndCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open CT0KernelEnv CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound)
open CT0Stack CT0Reg

/-- Preserve all public locations when a register instruction computes public data. -/
theorem pairedPublic [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V) (hne : d.cases ≠ []) (lt : -1 < form.seeIndex)
    (floor : form.seeFloor = none)
    {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    (x : d.Fields)
    (shape : ∀ c ∈ d.cases, RegShape form.seeIndex ks sites W fp (c.prog Rat x))

    {f : Nat → Bool}
    (preserve : ∀ r t, Agree (kernelPub f) r t → Agree (kernelPub f) (W r) (W t))
    (ending : ∀ {r0 : Regs} {s t : State}, LoadInv r0 s → t.regs = W s.regs → EndCore t) :
    Paired (d.encode x) f f := by
  intro sec r0 D extra
  let A := kernelDLab f sec (d.encode x) r0 D
  have ready : ∀ s, A.sinv s → UserReady form s := by
    intro s h
    have u := h.1.user
    obtain ⟨_, see, impl, census⟩ := (extra s h.2.2).2
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ lt, fun _ h => by simp [floor] at h,
      u.noAArch32Above, impl, u.securityEncoding, census⟩
  have bti : ∀ s, A.sinv s →
      btiFault (skipState ks { s with regs := Register.SEE.set form.seeIndex s.regs }) = false :=
    fun _ h => btiFault_of_btype h.1.btype _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _)
  have fr := regShape_frames hv hne x shape
  constructor
  · refine regShape_decodeExecute_spair hv x shape fr (kernelPub_pc _) ready
      (fun _ h => haltedAt_false_of_debugOff h.1.off) bti (fun _ h => h) ?_
      (fun _ _ => trivial) ?_
    · intro l hl
      refine Or.inr (fun s t h i hi => ?_)
      obtain rfl := List.mem_singleton.mp hi
      exact preserve _ _ (agreeIndex form.seeIndex h.1.regs) _ hl
    · intro s hs
      exact ⟨ending ((loadInv_core r0).2.2.2.2 form.seeIndex s (extra s hs.2.2).1) rfl, trivial⟩
  · intro s hs
    exact form_ok hv x hs.1.off (ready s hs) fun c hc =>
      ⟨_, regShape_run_exact (shape c hc) s (bti s hs)⟩

open KitL1
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {f g : Nat → Bool}



omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem gprAgree {r t : Regs} (h : Agree (kernelPub f) r t) (i : Fin 31)
    (vis : f i.val = false) : r.gpr[i] = t.gpr[i] := by
  have all : ∀ j : Fin 31, Loc.gpr j ∈ pubBound := by decide +kernel
  have e := h (.gpr i) (List.mem_filter.mpr ⟨all i,by simp [kernelKeep, vis]⟩)
  have a := congrArg (fun q : Regs => q.gpr[i]) e
  simpa [Loc.copy] using a

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem writeAgree {r t : Regs} {pub : List Loc} (h : Agree pub r t) (i : Fin 31)
    (v : BitVec 64) :
    Agree pub {r with gpr := r.gpr.set i.val v} {t with gpr := t.gpr.set i.val v} := by
  intro l hl
  have e := h l hl
  have a := congrArg (fun q : Regs => {q with gpr := q.gpr.set i.val v}) e
  cases l with
  | gpr j =>
    have b := congrArg (fun q : Regs => q.gpr[j]) e
    simp [Loc.copy] at b
    simp only [Loc.copy]
    congr 1
    ext k hk : 1
    by_cases eq : k = j.val
    · subst k
      simp [Vector.getElem_set, b]
    simp [Vector.getElem_set, Ne.symm eq]
  | field z => cases z <;> simpa [Loc.copy] using a
  | _ => simpa [Loc.copy] using a

open Impl.Forms.AddSubImm

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem spResult (op : Bool) (x : Impl.Forms.AddSubImm.Fields)
    (dst : x.Rd.toNat = 31) (r : Regs) :
    writeResult false op x r = {r with SP_EL0 := (result false op x r).1} := by
  simp only [writeResult, writeDst, dst, Nat.lt_irrefl, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem immKeep (op : Bool) (x : Impl.Forms.AddSubImm.Fields)
    (src : x.Rn.toNat < 31 → f x.Rn.toNat = false) (r t : Regs) (h : Agree (kernelPub f) r t) :
    Agree (kernelPub f) (writeResult false op x r) (writeResult false op x t) := by
  have same : op64 x.Rn r = op64 x.Rn t := by
    unfold op64
    split
    · rename_i lt
      exact gprAgree h ⟨_,lt⟩ (src lt)
    exact spAgree h
  have eq : result false op x r = result false op x t := by
    simp only [result, op32, same]
  by_cases lt : x.Rd.toNat < 31
  · simp only [writeResult, writeDst, lt, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, eq]
    exact writeAgree h ⟨_,lt⟩ _
  have dst : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
  rw [spResult op x dst,spResult op x dst,eq]
  exact agreeSP h _

theorem addPublic (x : Impl.Forms.AddSubImm.Fields)
    (src : x.Rn.toNat < 31 → f x.Rn.toNat = false) :
    Paired (Impl.Forms.AddSubImm.Add.data.encode x) f f := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubImm.Add.form Impl.Forms.AddSubImm.Add.data rfl
  refine pairedPublic (sites := [3921,3922,3923]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false false x) Rat)
    (immKeep false x src) ?_
  intro r0 s t h eq
  by_cases lt : x.Rd.toNat < 31
  · exact endDst h x.Rd lt (result false false x s.regs).1 eq
  have dst : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
  exact endSP h _ (eq.trans (spResult false x dst _))

theorem subPublic (x : Impl.Forms.AddSubImm.Fields)
    (src : x.Rn.toNat < 31 → f x.Rn.toNat = false) :
    Paired (Impl.Forms.AddSubImm.Sub.data.encode x) f f := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubImm.Sub.form Impl.Forms.AddSubImm.Sub.data rfl
  refine pairedPublic (sites := [3921,3922,3923]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false true x) Rat)
    (immKeep true x src) ?_
  intro r0 s t h eq
  by_cases lt : x.Rd.toNat < 31
  · exact endDst h x.Rd lt (result false true x s.regs).1 eq
  have dst : x.Rd.toNat = 31 := by have := x.Rd.isLt; omega
  exact endSP h _ (eq.trans (spResult true x dst _))

open Impl.Forms.AddSubShift

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem readAgree (n : BitVec 5) (src : n.toNat < 31 → f n.toNat = false)
    {r t : Regs} (h : Agree (kernelPub f) r t) :
    rd64 n r = rd64 n t ∧ rd32 n r = rd32 n t := by
  by_cases lt : n.toNat < 31
  · have e : r.gpr[n.toNat] = t.gpr[n.toNat] := gprAgree h ⟨_,lt⟩ (src lt)
    simp [rd64,rd32,lt,e]
  have z : n.toNat = 31 := by have := n.isLt; omega
  simp [rd64,rd32,z]

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem writeXAgree (n : BitVec 5) (v : BitVec 64) {r t : Regs}
    (h : Agree (kernelPub f) r t) :
    Agree (kernelPub f) (writeX64 n v r) (writeX64 n v t) := by
  by_cases lt : n.toNat < 31
  · have eq (u : Regs) : u.gpr.setIfInBounds n.toNat v = u.gpr.set n.toNat v lt := by
      ext i hi : 1
      simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
    simp only [writeX64, Nat.ne_of_lt lt, ↓reduceIte, eq]
    exact writeAgree h ⟨_,lt⟩ v
  have z : n.toNat = 31 := by have := n.isLt; omega
  simpa only [writeX64,z,↓reduceIte] using h

theorem orrPublic (x : Impl.Forms.LogicalShift.Orr.Fields)
    (good : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) = false)
    (src : x.Rn.toNat < 31 → f x.Rn.toNat = false)
    (src2 : x.Rm.toNat < 31 → f x.Rm.toNat = false) :
    Paired (Impl.Forms.LogicalShift.Orr.data.encode x) f f := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalShift.Orr.form Impl.Forms.LogicalShift.Orr.data rfl
  refine pairedPublic (sites := [3957]) hv (by intro h; cases h) (by decide) rfl x
    (logical_cases .LogicalOp_ORR false false Impl.Forms.LogicalShift.Orr.operands x _ _ good Rat)
    ?_ ?_
  · intro r t h
    let o := Impl.Forms.LogicalShift.Orr.operands x
    have a := readAgree o.Rn src h
    have b := readAgree o.Rm src2 h
    have eq : Impl.Forms.LogicalShift.result .LogicalOp_ORR false o r =
        Impl.Forms.LogicalShift.result .LogicalOp_ORR false o t := by
      simp only [Impl.Forms.LogicalShift.result,a.1,a.2,b.1,b.2]
    unfold Impl.Forms.LogicalShift.writeResult
    rw [eq]
    exact writeXAgree _ _ h
  intro r0 s t h eq
  unfold Impl.Forms.LogicalShift.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0StackReg
