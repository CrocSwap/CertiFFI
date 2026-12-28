/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroDecode

open IsaWitness.Release.Export.KitL1 (SelShape addSubImm_prog logicalImm_prog logical_cases moveWide_prog selShape_cases)
open IsaWitness.Release.Export.KitTwoRunStep (agree_of_frames regShape_decodeExecute_spair regShape_run_exact selExecRegs selExecRegs_frames selShape_decodeExecute_spair selShape_run_exact)
open IsaWitness.Release.Export.SvebM1b (RegShape addSub_prog bitfield_prog btiCases_shape guardedCases_shape)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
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

def Paired (w : BitVec 32) (f g : Nat → Bool) : Prop :=
  ∀ (sec : Nat → Prop) (r0 : Regs) (D : State → Prop),
    (∀ s, D s → LoadInv r0 s ∧ AluExtra s) →
    SPairM eraseValue
      (kernelDLab f sec w r0 D) (kernelDLab f sec w r0 D)
      (kernelELab g sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 w : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 w) ∧
    ∀ s, (kernelDLab f sec w r0 D).sinv s →
      ∃ t, (__DecodeExecute (real := Rat) .__A64 w : SailM Unit) s = .ok () t

def Disjoint (fp : Footprint) (g : Nat → Bool) : Prop :=
  (∀ w ∈ fp, w.overlaps (Loc.bInt .SEE) = false) ∧
  ∀ l ∈ kernelPub g, l = Loc.bInt .SEE ∨
    (Loc.bInt .SEE :: fp).all (fun w => !w.overlaps l) = true

theorem paired_of_shape [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V) (hne : d.cases ≠ []) (lt : -1 < form.seeIndex)
    (floor : form.seeFloor = none)
    {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    (x : d.Fields)
    (shape : ∀ c ∈ d.cases, RegShape form.seeIndex ks sites W fp (c.prog Rat x))
    {f g : Nat → Bool} (mono : ∀ i, f i = true → g i = true)
    (safe : Disjoint fp g)
    (ending : ∀ {r0 : Regs} {s t : State}, LoadInv r0 s → t.regs = W s.regs → EndCore t) :
    Paired (d.encode x) f g := by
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
      rcases safe.2 l hl with rfl | clear
      · refine Or.inr (fun s t _ => ?_)
        have a := agree_of_frames fr (Register.SEE.set form.seeIndex s.regs) safe.1
        have b := agree_of_frames fr (Register.SEE.set form.seeIndex t.regs) safe.1
        have eq : Agree [Loc.bInt .SEE] (Register.SEE.set form.seeIndex s.regs)
            (Register.SEE.set form.seeIndex t.regs) := by
          intro m hm
          simp only [List.mem_singleton] at hm
          subst m
          simp [Loc.copy, Register.SEE]
        exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
          (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
            (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm a) eq) b
      · exact Or.inl ⟨kernelPub_mono mono l hl, clear⟩
    · intro s hs
      exact ⟨ending ((loadInv_core r0).2.2.2.2 form.seeIndex s (extra s hs.2.2).1) rfl, trivial⟩
  · intro s hs
    exact form_ok hv x hs.1.off (ready s hs) fun c hc =>
      ⟨_, regShape_run_exact (shape c hc) s (bti s hs)⟩

/-- A register operation whose writes are confined to NZCV and one GPR preserves
the control fields. Its arithmetic result need not be evaluated. -/
theorem pairedFramed [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V) (hne : d.cases ≠ []) (lt : -1 < form.seeIndex)
    (floor : form.seeFloor = none)
    {ks sites : List Nat} {W : Regs → Regs} {fp : Footprint}
    (x : d.Fields)
    (shape : ∀ c ∈ d.cases, RegShape form.seeIndex ks sites W fp (c.prog Rat x))
    {f g : Nat → Bool} (mono : ∀ i, f i = true → g i = true)
    (safe : Disjoint fp g) (flags : Bool) (rd : BitVec 5)
    (writes : fp = (if flags then [Loc.nzcv] else []) ++
      (if h : rd.toNat < 31 then [Loc.gpr ⟨rd.toNat,h⟩] else [])) :
    Paired (d.encode x) f g := by
  refine paired_of_shape hv hne lt floor x shape mono safe ?_
  intro r0 s t h eq
  have fr := regShape_frames hv hne x shape
  have clean : Agree IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs s.regs t.regs := by
    rw [eq]
    intro l hl
    have ok : ∀ w ∈ fp, w.overlaps l = false := by
      have clear : ∀ q ∈ IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs,
          Loc.nzcv.overlaps q = false ∧ ∀ i : Fin 31, (Loc.gpr i).overlaps q = false :=
        by decide +kernel
      rw [writes]
      intro w hw
      rcases List.mem_append.mp hw with m|m
      · split at m <;> simp only [List.mem_singleton,List.not_mem_nil] at m
        subst w
        exact (clear l hl).1
      split at m <;> simp only [List.mem_singleton,List.not_mem_nil] at m
      · subst w
        exact (clear l hl).2 _
    exact agree_of_frames fr s.regs ok l (List.mem_singleton_self l)
  have rst : fp.restore s.regs t.regs = s.regs := by rw [eq]; exact fr _
  have src : LoadInv r0 {s with regs := fp.restore s.regs t.regs} := by rw [rst]; exact h
  have ag : Agree IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs
      (fp.restore s.regs t.regs) t.regs := by rw [rst]; exact clean
  rw [writes] at src ag
  by_cases hr : rd.toNat < 31 <;> cases flags <;>
    simp only [Bool.false_eq_true, hr, ↓reduceIte,List.nil_append,List.cons_append] at src ag <;> {
    have z : StepReady {s with regs := t.regs} := by
      have u := src.ready.user
      exact ⟨IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree src.ready.off rfl rfl rfl ag
        rfl rfl rfl,⟨u.el0,u.aarch64,u.noAArch32Above,u.securityEncoding,u.aa64el0,u.pmuCounters⟩,
        ⟨src.ready.cycle.emulatorOff,src.ready.cycle.edesrZero⟩,src.ready.btt⟩
    have y := stepReady_same_regs (t := t) (s := {s with regs := t.regs}) rfl z
    exact ⟨y.off,y.user,src.icntr,src.ns⟩ }

open KitL1
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
  {f g : Nat → Bool}

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem disjointWrite (d : BitVec 5) (secret : g d.toNat = true) :
    Disjoint (if h : d.toNat < 31 then [Loc.gpr ⟨d.toNat, h⟩] else []) g := by
  constructor
  · intro w hw
    split at hw
    · simp only [List.mem_singleton] at hw
      subst w; rfl
    · contradiction
  intro l hl
  by_cases e : l = Loc.bInt .SEE
  · exact .inl e
  right
  have see : (Loc.bInt .SEE).overlaps l = false := by
    cases l with
    | bInt b =>
      have hne : Bank_Int.SEE ≠ b := fun h => e (by rw [h])
      change (Loc.bInt .SEE == Loc.bInt b) = false
      simp [hne]
    | _ => rfl
  simp only [List.all_cons, see, Bool.not_false, Bool.true_and]
  split
  · have hk := (List.mem_filter.mp hl).2
    cases l with
    | gpr j =>
      have ne : d.toNat ≠ j.val := by
        intro he
        rw [he] at secret
        simp [kernelKeep, secret] at hk
      rename_i hd
      change (!(Loc.gpr ⟨d.toNat,hd⟩ == Loc.gpr j) && true) = true
      simp [Fin.ext_iff,ne]
    | _ => rfl
  · rfl

theorem movz (x : Forms.MoveWide.Fields) (valid : Forms.MoveWide.bad x = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.MoveWide.Movz.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.MoveWide.Movz.form Forms.MoveWide.Movz.data rfl
  refine paired_of_shape (sites := [4658]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (moveWide_prog .MoveWideOp_Z x valid) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd (Forms.MoveWide.result .MoveWideOp_Z x s.regs) s h) eq

theorem movk (x : Forms.MoveWide.Fields) (valid : Forms.MoveWide.bad x = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.MoveWide.Movk.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.MoveWide.Movk.form Forms.MoveWide.Movk.data rfl
  refine paired_of_shape (sites := [4658]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (moveWide_prog .MoveWideOp_K x valid) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd (Forms.MoveWide.result .MoveWideOp_K x s.regs) s h) eq

theorem movn (x : Forms.MoveWide.Fields) (valid : Forms.MoveWide.bad x = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.MoveWide.Movn.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.MoveWide.Movn.form Forms.MoveWide.Movn.data rfl
  refine paired_of_shape (sites := [4658]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (moveWide_prog .MoveWideOp_N x valid) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd (Forms.MoveWide.result .MoveWideOp_N x s.regs) s h) eq

theorem sbfm (x : Forms.MaskImmediate.Fields)
    (nr : Forms.Bitfield.rejectsBeforeBti x = false)
    (hw : Forms.Bitfield.wrongFields x = false) (hm : (Forms.Bitfield.masks x).isSome = true)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.Bitfield.Sbfm.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Bitfield.Sbfm.form Forms.Bitfield.Sbfm.data rfl
  refine paired_of_shape (sites := []) hv (by intro h; cases h) (by decide) rfl x
    (guardedCases_shape _ _ _ _ x nr _ _ _ (bitfield_prog true true x hw hm) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Forms.Bitfield.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem ubfm (x : Forms.MaskImmediate.Fields)
    (nr : Forms.Bitfield.rejectsBeforeBti x = false)
    (hw : Forms.Bitfield.wrongFields x = false) (hm : (Forms.Bitfield.masks x).isSome = true)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.Bitfield.Ubfm.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.Bitfield.Ubfm.form Forms.Bitfield.Ubfm.data rfl
  refine paired_of_shape (sites := []) hv (by intro h; cases h) (by decide) rfl x
    (guardedCases_shape _ _ _ _ x nr _ _ _ (bitfield_prog false true x hw hm) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Forms.Bitfield.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem sbc (x : Forms.AddSubCarry.Sbc.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.AddSubCarry.Sbc.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.AddSubCarry.Sbc.form Forms.AddSubCarry.Sbc.data rfl
  refine pairedFramed (sites := Forms.AddSubCarry.drawSites)
    (W := Forms.AddSubCarry.writeResult false true (Forms.AddSubCarry.Sbc.operands x))
    (fp := Forms.AddSubCarry.footprint false (Forms.AddSubCarry.Sbc.operands x))
    hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ rfl Rat) mono (disjointWrite _ secret) false x.Rd rfl

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem withFlags {fp : Footprint} (h : Disjoint fp g) : Disjoint (Loc.nzcv :: fp) g := by
  constructor
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · exact h.1 w hw
  intro l hl
  rcases h.2 l hl with e | a
  · exact .inl e
  have z : ∀ l ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.pubBound,
      Loc.nzcv.overlaps l = false := by decide +kernel
  right
  simpa only [List.all_cons, z l (kernelPub_bound g l hl), Bool.not_false, Bool.true_and] using a

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem endFlags {r0 : Regs} {s t : State} (h : LoadInv r0 s) (rd : BitVec 5)
    (v : BitVec 64) (fl : BitVec 4)
    (eq : t.regs = Impl.Forms.AddSubShift.writeX64 rd v (Impl.Forms.AddSubImm.setNZCV fl s.regs)) :
    EndCore t := by
  apply endNZCV (loadInv_write rd v s h) fl
  rw [eq]
  unfold Impl.Forms.AddSubShift.writeX64
  split <;> rfl

theorem addsShift (x : Impl.Forms.AddSubShift.Fields) (valid : Impl.Forms.AddSubShift.bad x = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubShift.Adds.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubShift.Adds.form Impl.Forms.AddSubShift.Adds.data rfl
  refine paired_of_shape (sites := [3918,3919,3920]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSub_prog true false x valid) Rat)
    mono (withFlags (disjointWrite _ secret)) ?_
  intro r0 s t h eq
  exact endFlags h x.Rd (Impl.Forms.AddSubShift.result true false x s.regs).1
    (Impl.Forms.AddSubShift.result true false x s.regs).2 eq

theorem addsImm (x : Impl.Forms.AddSubImm.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubImm.Adds.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubImm.Adds.form Impl.Forms.AddSubImm.Adds.data rfl
  refine paired_of_shape (sites := [3921,3922,3923]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog true false x) Rat)
    mono (withFlags (disjointWrite _ secret)) ?_
  intro r0 s t h eq
  refine endFlags h x.Rd (Impl.Forms.AddSubImm.result true false x s.regs).1
    (Impl.Forms.AddSubImm.result true false x s.regs).2 ?_
  rw [eq]
  unfold Impl.Forms.AddSubImm.writeResult Impl.Forms.AddSubImm.writeDst Impl.Forms.AddSubShift.writeX64
  by_cases hr : x.Rd.toNat < 31
  · have vec : ∀ (v : Vector (BitVec 64) 31) (a : BitVec 64),
        v.setIfInBounds x.Rd.toNat a = v.set x.Rd.toNat a hr := by
      intro v a
      ext i hi : 1
      simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
    simp only [hr, Nat.ne_of_lt hr, vec, ↓reduceDIte, ↓reduceIte]
  · have he : x.Rd.toNat = 31 := by omega
    simp only [he, ↓reduceDIte, ↓reduceIte, Nat.lt_irrefl]

theorem subsShift (x : Impl.Forms.AddSubShift.Fields) (valid : Impl.Forms.AddSubShift.bad x = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubShift.Subs.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubShift.Subs.form Impl.Forms.AddSubShift.Subs.data rfl
  refine paired_of_shape (sites := [3918,3919,3920]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSub_prog true true x valid) Rat)
    mono (withFlags (disjointWrite _ secret)) ?_
  intro r0 s t h eq
  exact endFlags h x.Rd (Impl.Forms.AddSubShift.result true true x s.regs).1
    (Impl.Forms.AddSubShift.result true true x s.regs).2 eq


theorem selectPaired {form : Form} {d : FormData form}
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid d Q V) (lt : -1 < form.seeIndex) (floor : form.seeFloor = none)
    (x : d.Fields) {inc inv : Bool} {op : Impl.Forms.Conditional.Operands}
    (shape : ∀ c ∈ d.cases, SelShape form.seeIndex [] inc inv op (c.prog Rat x))
    (mono : ∀ i, f i = true → g i = true) (secret : g op.Rd.toNat = true) :
    Paired (d.encode x) f g := by
  intro sec r0 D extra
  let A := kernelDLab f sec (d.encode x) r0 D
  have ready : ∀ s, A.sinv s → UserReady form s := by
    intro s h
    have u := h.1.user
    obtain ⟨_, see, impl, census⟩ := (extra s h.2.2).2
    exact ⟨u.el0, u.aarch64, u.aa64el0, see ▸ lt, (fun k hk => by simp [floor] at hk),
      u.noAArch32Above, impl, u.securityEncoding, census⟩
  constructor
  · refine selShape_decodeExecute_spair hv x shape (kernelPub_pc _) ready
      (fun _ hs => haltedAt_false_of_debugOff hs.1.off)
      (fun _ hs => btiFault_of_btype hs.1.btype _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _))
      (fun _ h => h) ?_ (fun _ _ => trivial) ?_
    · intro l hl
      have clear := disjointWrite op.Rd secret
      rcases clear.2 l hl with rfl | hdisj
      · refine Or.inr (fun s s' _ hf => ?_)
        have hx : ∀ w ∈ IsaWitness.Forms.Impl.LdstKit.xFp
            (op).Rd,
            w.overlaps (Loc.bInt .SEE) = false := clear.1
        have hspe : ∀ w ∈ Impl.Forms.Conditional.sampleFootprint,
            w.overlaps (Loc.bInt .SEE) = false := by decide +kernel
        have ha := selExecRegs_frames inc inv
          (op)
          (Register.SEE.set form.seeIndex s.regs)
          s hf hx hspe
        have hb := selExecRegs_frames inc inv
          (op)
          (Register.SEE.set form.seeIndex s'.regs)
          s hf hx hspe
        have hsee_eq : Agree [Loc.bInt .SEE]
            (Register.SEE.set form.seeIndex s.regs)
            (Register.SEE.set form.seeIndex s'.regs) := by
          intro l' hl'
          simp only [List.mem_singleton] at hl'
          rw [hl']
          simp [Loc.copy, Register.SEE]
        exact IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
          (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_trans
            (IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts.agree_symm ha) hsee_eq) hb
      · refine Or.inl ⟨kernelPub_mono mono l hl, ?_⟩
        have hsamp : ∀ l ∈ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.pubBound,
            Impl.Forms.Conditional.sampleFootprint.all (fun w => !w.overlaps l) = true := by decide +kernel
        rw [List.all_cons, List.all_append, hsamp l (kernelPub_bound g l hl), Bool.and_true]
        exact hdisj
    · intro s hs
      refine ⟨?_, trivial⟩
      have ha := (loadInv_core r0).2.2.2.2 form.seeIndex s (extra s hs.2.2).1
      unfold selExecRegs
      dsimp only
      let o := op
      let r := Register.SEE.set form.seeIndex s.regs
      let val := Impl.Forms.Conditional.selectValue inc inv
        (Impl.Forms.Conditional.holds o.condition r.PSTATE) o r
      have hw := loadInv_write o.Rd val _ ha
      split
      · rename_i he
        exact absurd (hw.ready.off.speIdle.symm.trans he) (by decide)
      · exact end_of_load_regs hw rfl
  · intro s hs
    exact form_ok hv x hs.1.off (ready s hs) fun c hc =>
      ⟨_, selShape_run_exact (shape c hc) s
        (btiFault_of_btype hs.1.btype _ (IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _))⟩

theorem csinc (x : Impl.Forms.Conditional.Csinc.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.Conditional.Csinc.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.Conditional.Csinc.form Impl.Forms.Conditional.Csinc.data rfl
  exact selectPaired hv (by decide) rfl x
    (selShape_cases true false Impl.Forms.Conditional.Csinc.operands
      Impl.Forms.Conditional.Csinc.form.seeIndex [] x Rat) mono secret

theorem csinv (x : Impl.Forms.Conditional.Csinv.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.Conditional.Csinv.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.Conditional.Csinv.form Impl.Forms.Conditional.Csinv.data rfl
  exact selectPaired hv (by decide) rfl x
    (selShape_cases false true Impl.Forms.Conditional.Csinv.operands
      Impl.Forms.Conditional.Csinv.form.seeIndex [] x Rat) mono secret

theorem csel (x : Impl.Forms.Conditional.Csel.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.Conditional.Csel.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.Conditional.Csel.form Impl.Forms.Conditional.Csel.data rfl
  exact selectPaired hv (by decide) rfl x
    (selShape_cases false false Impl.Forms.Conditional.Csel.operands
      Impl.Forms.Conditional.Csel.form.seeIndex [] x Rat) mono secret

theorem csneg (x : Impl.Forms.Conditional.Csneg.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.Conditional.Csneg.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.Conditional.Csneg.form Impl.Forms.Conditional.Csneg.data rfl
  exact selectPaired hv (by decide) rfl x
    (selShape_cases true true Impl.Forms.Conditional.Csneg.operands
      Impl.Forms.Conditional.Csneg.form.seeIndex [] x Rat) mono secret

theorem orn (x : Impl.Forms.LogicalShift.Orn.Fields)
    (good : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalShift.Orn.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalShift.Orn.form Impl.Forms.LogicalShift.Orn.data rfl
  refine paired_of_shape (sites := [3957]) hv (by intro h; cases h) (by decide) rfl x
    (logical_cases .LogicalOp_ORR true false Impl.Forms.LogicalShift.Orn.operands x _ _ good Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalShift.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem orr (x : Impl.Forms.LogicalShift.Orr.Fields)
    (good : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalShift.Orr.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalShift.Orr.form Impl.Forms.LogicalShift.Orr.data rfl
  refine paired_of_shape (sites := [3957]) hv (by intro h; cases h) (by decide) rfl x
    (logical_cases .LogicalOp_ORR false false Impl.Forms.LogicalShift.Orr.operands x _ _ good Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalShift.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem andShift (x : Impl.Forms.LogicalShift.And.Fields)
    (good : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalShift.And.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalShift.And.form Impl.Forms.LogicalShift.And.data rfl
  refine paired_of_shape (sites := [3957]) hv (by intro h; cases h) (by decide) rfl x
    (logical_cases .LogicalOp_AND false false Impl.Forms.LogicalShift.And.operands x _ _ good Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalShift.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq

theorem bic (x : Impl.Forms.LogicalShift.Bic.Fields)
    (good : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalShift.Bic.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalShift.Bic.form Impl.Forms.LogicalShift.Bic.data rfl
  refine paired_of_shape (sites := [3957]) hv (by intro h; cases h) (by decide) rfl x
    (logical_cases .LogicalOp_AND true false Impl.Forms.LogicalShift.Bic.operands x _ _ good Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalShift.writeResult at eq
  exact end_of_load_regs (loadInv_write x.Rd _ s h) eq


omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem dstSecret (rd : BitVec 5) (dst : rd.toNat < 31) (secret : g rd.toNat = true) :
    Disjoint (Impl.Forms.AddSubImm.dstFootprint false rd) g := by
  have ok := disjointWrite rd secret
  simpa only [Impl.Forms.AddSubImm.dstFootprint, dst, ↓reduceDIte] using ok

omit [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts] in
theorem endDst {r0 : Regs} {s t : State} (h : LoadInv r0 s) (rd : BitVec 5)
    (dst : rd.toNat < 31) (v : BitVec 64)
    (eq : t.regs = Impl.Forms.AddSubImm.writeDst false rd v s.regs) :
    EndCore t := by
  apply end_of_load_regs (loadInv_write rd v s h)
  rw [eq]
  change _ = Impl.Forms.AddSubShift.writeX64 rd v s.regs
  unfold Impl.Forms.AddSubImm.writeDst Impl.Forms.AddSubShift.writeX64
  have vec : s.regs.gpr.setIfInBounds rd.toNat v = s.regs.gpr.set rd.toNat v dst := by
    ext i hi : 1
    simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
  simp only [dst, Nat.ne_of_lt dst, vec, ↓reduceDIte, ↓reduceIte]

theorem andImm (x : Impl.Forms.MaskImmediate.Fields)
    (nr : Impl.Forms.LogicalImm.rejectsBeforeBti x = false)
    (hw : Impl.Forms.LogicalImm.wrongWidth x = false)
    (hm : (Impl.Forms.LogicalImm.masks x).isSome = true) (dst : x.Rd.toNat < 31)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.LogicalImm.And.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.LogicalImm.And.form Impl.Forms.LogicalImm.And.data rfl
  refine paired_of_shape (sites := [3943]) hv (by intro h; cases h) (by decide) rfl x
    (guardedCases_shape _ _ _ _ x nr _ _ _ (logicalImm_prog .LogicalOp_AND false x hw hm) Rat)
    mono (dstSecret _ dst secret) ?_
  intro r0 s t h eq
  unfold Impl.Forms.LogicalImm.resultRegs at eq
  exact endDst h x.Rd dst _ eq

theorem subImm (x : Impl.Forms.AddSubImm.Fields) (dst : x.Rd.toNat < 31)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubImm.Sub.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubImm.Sub.form Impl.Forms.AddSubImm.Sub.data rfl
  refine paired_of_shape (sites := [3921,3922,3923]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false true x) Rat)
    mono (dstSecret _ dst secret) ?_
  intro r0 s t h eq
  exact endDst h x.Rd dst (Impl.Forms.AddSubImm.result false true x s.regs).1 eq

theorem subShift (x : Impl.Forms.AddSubShift.Fields) (valid : Impl.Forms.AddSubShift.bad x = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubShift.Sub.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubShift.Sub.form Impl.Forms.AddSubShift.Sub.data rfl
  refine paired_of_shape (sites := [3918,3919,3920]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSub_prog false true x valid) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd (Impl.Forms.AddSubShift.result false true x s.regs).1 s h) eq

theorem addImm (x : Impl.Forms.AddSubImm.Fields) (dst : x.Rd.toNat < 31)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubImm.Add.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubImm.Add.form Impl.Forms.AddSubImm.Add.data rfl
  refine paired_of_shape (sites := [3921,3922,3923]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSubImm_prog false false x) Rat)
    mono (dstSecret _ dst secret) ?_
  intro r0 s t h eq
  exact endDst h x.Rd dst (Impl.Forms.AddSubImm.result false false x s.regs).1 eq

theorem addShift (x : Impl.Forms.AddSubShift.Fields) (valid : Impl.Forms.AddSubShift.bad x = false)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Impl.Forms.AddSubShift.Add.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Impl.Forms.AddSubShift.Add.form Impl.Forms.AddSubShift.Add.data rfl
  refine paired_of_shape (sites := [3918,3919,3920]) hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ (addSub_prog false false x valid) Rat)
    mono (disjointWrite _ secret) ?_
  intro r0 s t h eq
  exact end_of_load_regs (loadInv_write x.Rd (Impl.Forms.AddSubShift.result false false x s.regs).1 s h) eq

theorem adc (x : Forms.AddSubCarry.Adc.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.AddSubCarry.Adc.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.AddSubCarry.Adc.form Forms.AddSubCarry.Adc.data rfl
  refine pairedFramed (sites := Forms.AddSubCarry.drawSites)
    (W := Forms.AddSubCarry.writeResult false false (Forms.AddSubCarry.Adc.operands x))
    (fp := Forms.AddSubCarry.footprint false (Forms.AddSubCarry.Adc.operands x))
    hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ rfl Rat) mono (disjointWrite _ secret) false x.Rd rfl

theorem adcs (x : Forms.AddSubCarry.Adcs.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.AddSubCarry.Adcs.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.AddSubCarry.Adcs.form Forms.AddSubCarry.Adcs.data rfl
  refine pairedFramed (sites := Forms.AddSubCarry.drawSites)
    (W := Forms.AddSubCarry.writeResult true false (Forms.AddSubCarry.Adcs.operands x))
    (fp := Forms.AddSubCarry.footprint true (Forms.AddSubCarry.Adcs.operands x))
    hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ rfl Rat) mono (withFlags (disjointWrite _ secret)) true x.Rd rfl

theorem sbcs (x : Forms.AddSubCarry.Sbcs.Fields)
    (mono : ∀ i, f i = true → g i = true) (secret : g x.Rd.toNat = true) :
    Paired (Forms.AddSubCarry.Sbcs.data.encode x) f g := by
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid
    Forms.AddSubCarry.Sbcs.form Forms.AddSubCarry.Sbcs.data rfl
  refine pairedFramed (sites := Forms.AddSubCarry.drawSites)
    (W := Forms.AddSubCarry.writeResult true true (Forms.AddSubCarry.Sbcs.operands x))
    (fp := Forms.AddSubCarry.footprint true (Forms.AddSubCarry.Sbcs.operands x))
    hv (by intro h; cases h) (by decide) rfl x
    (btiCases_shape _ _ _ x _ _ _ rfl Rat) mono (withFlags (disjointWrite _ secret)) true x.Rd rfl

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Reg
end
