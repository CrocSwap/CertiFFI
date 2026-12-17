/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0WLdp
public import IsaWitness.Release.Export.TwoRunLeafUpdate
public import IsaWitness.Release.TwoRun.FetchReadyFrame

/-! # `LessThanBit.CT0WLdpFrame`: `LtbCoreM` kept by the in-step updates of a word

The updates a word's step makes besides its result, as `ldp_decodeExecute_spairWX` lists them:
a `SEE` write (`ltbCoreM_seeSet`), `X[d]` writes (`ltbCoreM_writeX64`), choice-occurrence and other
same-registers same-memory changes (`ltbCoreM_sameRegs`), and a walk's leaf update
(`ltbCoreM_leafUpdate`, under `ReadDescDisjoint`: no EL0-readable PA is a descriptor byte, so the
AF / dirty-flag write changes no code or limb byte). The EL0 views (`CodeImage`, `LimbPAs`) move
by `cfgAt` and memory congruence (`CoreFrame`) or along the update's one-step `TakenInv`
(`TwoRunLeafUpdate`); the register-only conjuncts are untouched; `Debug.Off` by
`FetchReadyFrame` or `stepReady_same_regs`. `readDescDisjoint_congr` moves `ReadDescDisjoint`.
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
namespace CertiFFI.Generic.Card.LessThanBit.CT0WLdpFrame
set_option autoImplicit false

/-! ## View congruence -/

theorem memOf_congr {s t : State} (hm : t.mem = s.mem) : Translate.memOf t = Translate.memOf s := by
  unfold Translate.memOf; rw [hm]

/-- The EL0 data-read access. -/
abbrev rdAcc : Translate.Access := { fetch := false, read := true, write := false, aligned := true }

theorem el0ReadPA_of_ok {t : State} {y : BitVec 64} {c : Translate.Cfg} {p : Nat}
    {u : Option Translate.LeafUpdate} (hc : Translate.cfgAt t y = some c)
    (hok : Translate.okResult (Translate.translate c (Translate.memOf t) rdAcc y) = some (p, u)) :
    Translate.el0ReadPA? t y = some p := by
  simp [Translate.el0ReadPA?, hc, hok]

theorem ok_of_el0ReadPA {t : State} {y : BitVec 64} {c : Translate.Cfg} {p : Nat}
    (hc : Translate.cfgAt t y = some c) (h : Translate.el0ReadPA? t y = some p) :
    ∃ u, Translate.okResult (Translate.translate c (Translate.memOf t) rdAcc y) = some (p, u) := by
  rcases hk : Translate.okResult (Translate.translate c (Translate.memOf t) rdAcc y) with
    _ | ⟨p0, u0⟩
  · simp [Translate.el0ReadPA?, hc, hk] at h
  · refine ⟨u0, ?_⟩
    simp [Translate.el0ReadPA?, hc, hk] at h
    subst h
    rfl

section congr
variable {s t : State} (hc : ∀ va, Translate.cfgAt t va = Translate.cfgAt s va) (hm : t.mem = s.mem)
include hc hm

theorem codeImage_congr {base : BitVec 64} (h : CodeImage base s) : CodeImage base t :=
  fun j hj => (codeAtPC_congr hc hm _ _ _ _ _).2 (h j hj)

theorem limbPAs_congr {p : BitVec 64} {sec : Nat → Prop} (h : LimbPAs p sec s) :
    LimbPAs p sec t := by
  intro i hi
  obtain ⟨a, b, d⟩ := h i hi
  refine ⟨by rw [el0ReadByte?_congr hc hm]; exact a, (normalLeaf_congr hc hm _).2 b,
    fun c hct pa u hok => d c ((hc _).symm.trans hct) pa u ?_⟩
  rwa [memOf_congr hm] at hok

theorem readDescDisjoint_congr (h : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s) :
    IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint t := by
  intro x y c pa hy hx a ha
  have hpa : Translate.el0ReadPA? t x = Translate.el0ReadPA? s x := by
    unfold Translate.el0ReadPA?; rw [hc x, memOf_congr hm]
  rw [hc] at hy
  rw [memOf_congr hm] at ha
  rw [hpa] at hx
  exact h x y c pa hy hx a ha

end congr

variable {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs}

/-- `StepReady` from `LtbCoreM`'s debug, user and readiness conjuncts. -/
theorem stepReady_of_core {s : State} (h : LtbCoreM base pa pb sec r0 s) :
    UserView.StepReady s :=
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.2.2.2.1⟩,
    h.2.2.2.2.2.2.2.2.2.1⟩

/-- `LtbCoreM` moves to a state with the same registers whose code and limb views hold. -/
theorem ltbCoreM_of_views {s t : State} (hr : t.regs = s.regs) (hcode : CodeImage base t)
    (hla : LimbPAs pa sec t) (hlb : LimbPAs pb sec t) (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0 t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hsr := IsaWitness.Std.UserView.CycleReads.stepReady_same_regs hr (stepReady_of_core h)
  obtain ⟨-, hwb, -, -, -, -, hnmi, hqp, htme, -, -, hprof, hicnt, -⟩ := h
  refine ⟨hcode, ?_, hla, hlb, hsr.off, hsr.user, ?_, ?_, ?_, hsr.btt, hsr.cycle.edesrZero, ?_,
    ?_, hsr.cycle.emulatorOff⟩ <;> (try unfold WalkBaseM) <;> rw [hr] <;> assumption

/-- Same registers, same memory (`choiceOcc`, tags, events changes). -/
theorem ltbCoreM_sameRegs {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : LtbCoreM base pa pb sec r0 s) : LtbCoreM base pa pb sec r0 t :=
  have hc := cfgAt_sameRegs hr
  ltbCoreM_of_views hr (codeImage_congr hc hm h.1) (limbPAs_congr hc hm h.2.2.1)
    (limbPAs_congr hc hm h.2.2.2.1) h

/-- A `SEE` write. -/
theorem ltbCoreM_seeSet {s : State} (v : Int) (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0 { s with regs := Register.SEE.set v s.regs } := by
  have hc := cfgAt_seeSet s v
  obtain ⟨hcode, hwb, hla, hlb, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩ := h
  exact ⟨codeImage_congr hc rfl hcode, hwb, limbPAs_congr hc rfl hla, limbPAs_congr hc rfl hlb,
    debugOff_seeSet' v hoff, (userCtx_seeSet s v).2 huser, hnmi, hqp, htme, hbtt, hed, hprof,
    hicnt, hemu⟩

/-- An `X[d]` write. -/
theorem ltbCoreM_writeX64 {s : State} (d : BitVec 5) (x : BitVec 64)
    (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0
      { s with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  have hc := cfgAt_writeX64' s d x
  have hcode := codeImage_congr hc rfl h.1
  have hla := limbPAs_congr hc rfl h.2.2.1
  have hlb := limbPAs_congr hc rfl h.2.2.2.1
  have hoff := debugOff_writeX64' d x h.2.2.2.2.1
  have huser := (userCtx_writeX64 s d x).2 h.2.2.2.2.2.1
  obtain ⟨-, hwb, -, -, -, -, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩ := h
  obtain ⟨g, hg⟩ := writeX64_eq d x s.regs
  rw [hg] at hcode hla hlb hoff huser ⊢
  exact ⟨hcode, hwb, hla, hlb, hoff, huser, hnmi, hqp, htme, hbtt, hed, hprof, hicnt, hemu⟩

/-- A walk's leaf update, under `ReadDescDisjoint`. -/
theorem ltbCoreM_leafUpdate
    [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    {s : State} {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access}
    {alt : Translate.Alt} (hc : Translate.cfgAt s va = some c)
    (halt : alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s)
    (h : LtbCoreM base pa pb sec r0 s) :
    LtbCoreM base pa pb sec r0 { s with mem := Translate.applyUpdate c.ee s.mem alt.update } := by
  have limb : ∀ {p : BitVec 64}, LimbPAs p sec s → LimbPAs p sec (upd s c alt) := by
    intro p hl i hi
    obtain ⟨a, b, d⟩ := hl i hi
    generalize p + 8 + BitVec.ofNat 64 i = y at a b d ⊢
    have e := el0Read_leafUpdate hc halt sep y
    refine ⟨by rw [e.2]; exact a, normalLeaf_leafUpdate hc halt b, fun c' hc' pa' u' hok => ?_⟩
    have hcs := (cfgAt_leafUpdate s c alt y).symm.trans hc'
    have h1 := el0ReadPA_of_ok hc' hok
    rw [e.1] at h1
    obtain ⟨u0, hk⟩ := ok_of_el0ReadPA hcs h1
    exact d c' hcs pa' u0 hk
  exact ltbCoreM_of_views (s := s) rfl (fun j hj => codeAtPC_leafUpdate hc halt sep (h.1 j hj))
    (limb h.2.2.1) (limb h.2.2.2.1) h

end CertiFFI.Generic.Card.LessThanBit.CT0WLdpFrame
