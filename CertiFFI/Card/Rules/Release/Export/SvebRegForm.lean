/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export

/-!
# `Release.Export.SvebRegForm`: the run of a register form's case program (Doug D1746; M1b B1a)

A register form's case program (`BtiStep.caseOff`/`caseOn`, or `EodCases.caseB`) is the decode
prefix (set `SEE`, draw counters), the branch-target check, draw counters, and one `setRegs` of a
register function `W`. When the form does not raise for the given fields and the branch-target
check does not fire, the run ends normally with registers `W (SEE.set see r)`.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- The register program: draw counters, then one `setRegs` of `W`. -/
def regProg (sites : List Nat) (W : Regs → Regs) (fp : Footprint) : Prog :=
  bumps sites (.setRegs (fun _ => W) fp .done)

theorem bumps_run (ks : List Nat) (p : Prog) (s : State) :
    ∃ s', (bumps ks p).run s = p.run s' ∧ s'.regs = s.regs ∧ s'.mem = s.mem := by
  induction ks generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨s', h, e, m⟩ :=
      ih { s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }
    exact ⟨s', h, e, m⟩

theorem regProg_run (sites : List Nat) (W : Regs → Regs) (fp : Footprint) (s : State) :
    ∃ t, (regProg sites W fp).run s = .ok () t ∧ t.regs = W s.regs ∧ t.mem = s.mem := by
  obtain ⟨s', h, e, m⟩ := bumps_run sites (.setRegs (fun _ => W) fp .done) s
  refine ⟨{ s' with regs := W s'.regs }, ?_, by rw [e], m⟩
  rw [regProg, h]; rfl

/-- The decode prefix, then `p`: `p` runs from a state with registers `SEE.set see r`. -/
theorem decodePrefix_run (see : Int) (ks : List Nat) (p : Prog) (s : State) :
    ∃ s', (decodePrefix see ks p).run s = p.run s' ∧
      s'.regs = Register.SEE.set see s.regs ∧ s'.mem = s.mem := by
  obtain ⟨s', h, e, m⟩ := bumps_run ks p { s with regs := Register.SEE.set see s.regs }
  exact ⟨s', h, e, m⟩

/-- **Register-form case run.** With the branch-target check off at the post-prefix registers
(`hbti`), both BTI cases of a register form run normally to `W (SEE.set see r)`. -/
theorem caseProg_run (see : Int) (ks sites : List Nat) (W : Regs → Regs) (fp : Footprint)
    (bti : Bool) (s : State)
    (hbti : ∀ s' : State, s'.regs = Register.SEE.set see s.regs → btiFault s' = false) :
    ∃ t, (decodePrefix see ks (if bti then .test btiFault
        (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => regProg sites W fp)
        (regProg sites W fp) else regProg sites W fp)).run s = .ok () t ∧
      t.regs = W (Register.SEE.set see s.regs) ∧ t.mem = s.mem := by
  obtain ⟨s', h, e, m⟩ := decodePrefix_run see ks _ s
  rw [h]
  cases bti with
  | false =>
    obtain ⟨t, ht, et, mt⟩ := regProg_run sites W fp s'
    exact ⟨t, ht, by rw [et, e], mt.trans m⟩
  | true =>
    have hf := hbti s' e
    obtain ⟨t, ht, et, mt⟩ := regProg_run sites W fp s'
    refine ⟨t, ?_, by rw [et, e], mt.trans m⟩
    simp only [↓reduceIte]
    conv => lhs; unfold Prog.run
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hf,
      Bool.false_eq_true, ↓reduceIte]
    exact ht

theorem canon_transfer (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (W : FormWitness f) (h : (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) :
    ∀ (P : (F : Type) → List (Case F) → (F → BitVec 32) → Prop),
      P D.Fields D.cases D.encode → P W.spec.Fields W.spec.cases W.spec.encode := by
  intro P hP
  unfold IsaWitness.Forms.Export.Inventory.canon
    IsaWitness.Forms.Api.Instance.inventory at h
  split at h
  · rename_i dd hdd
    change IsaWitness.Forms.Export.Inventory.fullData f = some dd at hdd
    rw [hdata] at hdd
    cases hdd
    cases h
    exact hP
  · cases h

/-- The program shape of a register form at fields `fl`: the decode prefix, the optional
branch-target check, then `regProg sites Wr fp`. -/
def RegShape (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint) (p : Prog) :
    Prop :=
  ∃ bti : Bool, p = decodePrefix see ks (if bti then .test btiFault
    (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => regProg sites Wr fp)
    (regProg sites Wr fp) else regProg sites Wr fp)

/-- **Case transfer.** A property `Q` of the case programs of the form's data `D` at the fields
`x` encoding `w` holds for every case program of every decoded form `classify` gives for `w`. -/
theorem case_transfer {real : Type} [SailReal real] {inv : InventoryWitnesses}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (w : BitVec 32) (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (Q : Prog → Prop) (hprog : ∀ c ∈ D.cases, Q (c.prog real x))
    (d : DecodedForm inv) (hd : classify inv w = some d)
    (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases) :
    Q (c.prog real d.fields) := by
  unfold classify at hd
  rw [hcf] at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rename_i W hinv
    split at hd
    · rename_i hm
      cases hd
      refine canon_transfer I hI f D hdata W (hcanon _ W hinv)
        (fun F cs enc => Function.Injective enc →
          ∀ c ∈ cs, ∀ fl : F, enc fl = w → Q (Case.prog c real fl)) ?_
        W.spec.encode_inj c hc _ (Classical.choose_spec (W.spec.encode_onto _ hm.1 hm.2))
      intro hinj c0 hc0 fl hfl
      have e : fl = x := hinj (hfl.trans hx.symm)
      subst e
      exact hprog c0 hc0
    · cases hd

/-- **Register-form case run, generic.** If every case of the form's data `D` has the register
shape at every fields value encoding to `w`, then every case of every decoded form `classify`
gives for `w` runs normally to `Wr (SEE.set see r)`. -/
theorem regForm_case_run {real : Type} [SailReal real] {inv : InventoryWitnesses}
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (w : BitVec 32) (hcf : classifyForm w = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (d : DecodedForm inv) (hd : classify inv w = some d)
    (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases) (s : State)
    (hbti : ∀ s' : State, s'.regs = Register.SEE.set see s.regs → btiFault s' = false) :
    ∃ t, (c.prog real d.fields).run s = .ok () t ∧
      t.regs = Wr (Register.SEE.set see s.regs) ∧ t.mem = s.mem := by
  unfold classify at hd
  rw [hcf] at hd
  dsimp only at hd
  split at hd
  · cases hd
  · rename_i W hinv
    split at hd
    · rename_i hm
      cases hd
      refine canon_transfer I hI f D hdata W (hcanon _ W hinv)
        (fun F cs enc => Function.Injective enc →
          ∀ c ∈ cs, ∀ fl : F, enc fl = w → ∃ t, (Case.prog c real fl).run s = .ok () t ∧
            t.regs = Wr (Register.SEE.set see s.regs) ∧ t.mem = s.mem) ?_
        W.spec.encode_inj c hc _ (Classical.choose_spec (W.spec.encode_onto _ hm.1 hm.2))
      intro hinj c0 hc0 fl hfl
      have e : fl = x := hinj (hfl.trans hx.symm)
      subst e
      obtain ⟨bti, hp⟩ := hprog c0 hc0
      obtain ⟨t, ht, et, mt⟩ := caseProg_run see ks sites Wr fp bti s hbti
      exact ⟨t, by rw [hp]; exact ht, et, mt⟩
    · cases hd

/-- The program shape of a BTI-split form's case at fields `x`, for any program `P0`: the decode
prefix, the optional branch-target check, then `P0`. -/
def BtiShape (see : Int) (ks : List Nat) (P0 : Prog) (p : Prog) : Prop :=
  ∃ bti : Bool, p = decodePrefix see ks (if bti then .test btiFault
    (.call (fun s => .exc (.branchTargetException (pcBits s))) fun _ => P0) P0 else P0)

/-- Every case of a BTI-split form whose program at `x` is `P0` has `BtiShape … P0`. -/
theorem btiCases_shapeG {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int)
    (ks : List Nat) (x : F) (P0 : Prog) (he : E.prog x = P0) (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases E see ks, BtiShape see ks P0 (c.prog real x) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · refine ⟨false, ?_⟩
    simp [IsaWitness.Forms.Impl.BtiStep.caseOff, he, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      decodePrefix, IsaWitness.Forms.Impl.BtiStep.bumps, bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, seeFootprint]
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · refine ⟨true, ?_⟩
    simp [IsaWitness.Forms.Impl.BtiStep.caseOn, he, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      decodePrefix, IsaWitness.Forms.Impl.BtiStep.bumps, bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, seeFootprint]
  · cases hc2

/-- A `BtiShape` program runs as `P0` from the post-prefix state, given the check is off there. -/
theorem btiShape_run (see : Int) (ks : List Nat) (P0 p : Prog) (hp : BtiShape see ks P0 p)
    (s : State)
    (hbti : ∀ s' : State, s'.regs = Register.SEE.set see s.regs → btiFault s' = false) :
    ∃ s', p.run s = P0.run s' ∧ s'.regs = Register.SEE.set see s.regs ∧ s'.mem = s.mem := by
  obtain ⟨bti, rfl⟩ := hp
  obtain ⟨s', h, e, m⟩ := decodePrefix_run see ks _ s
  refine ⟨s', ?_, e, m⟩
  rw [h]
  cases bti
  · rfl
  · have hf := hbti s' e
    conv => lhs; unfold Prog.run
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hf,
      Bool.false_eq_true, ↓reduceIte]

/-- Every case of a BTI-split form (`Forms.Impl.BtiStep.cases`) whose program at `x` is
`regProg sites Wr fp` has the register shape. -/
theorem btiCases_shape {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int)
    (ks : List Nat) (x : F) (sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (he : E.prog x = regProg sites Wr fp) (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases E see ks,
      RegShape see ks sites Wr fp (c.prog real x) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · refine ⟨false, ?_⟩
    simp [IsaWitness.Forms.Impl.BtiStep.caseOff, he, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      decodePrefix, IsaWitness.Forms.Impl.BtiStep.bumps, bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, seeFootprint]
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · refine ⟨true, ?_⟩
    simp [IsaWitness.Forms.Impl.BtiStep.caseOn, he, IsaWitness.Forms.Impl.BtiStep.decodePrefix,
      decodePrefix, IsaWitness.Forms.Impl.BtiStep.bumps, bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, seeFootprint]
  · cases hc2

/-- Every case of a guarded BTI-split form (`Forms.Impl.GuardedBtiStep.cases`) at fields `x` not
rejected before the BTI check, whose program at `x` is `regProg sites Wr fp`, has the register
shape. -/
theorem guardedCases_shape {F : Type} (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F)
    (reject : F → Bool) (see : Int) (ks : List Nat) (x : F) (hr : reject x = false)
    (sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (he : E.prog x = regProg sites Wr fp) (real : Type) [SailReal real] :
    ∀ c ∈ IsaWitness.Forms.Impl.GuardedBtiStep.cases E reject see ks,
      RegShape see ks sites Wr fp (c.prog real x) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc1
  · refine ⟨false, ?_⟩
    simp [IsaWitness.Forms.Impl.GuardedBtiStep.formCase, hr,
      IsaWitness.Forms.Impl.GuardedBtiStep.afterDecode, he,
      IsaWitness.Forms.Impl.BtiStep.decodePrefix, decodePrefix,
      IsaWitness.Forms.Impl.BtiStep.bumps, bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, seeFootprint]
  rcases List.mem_cons.1 hc1 with rfl | hc2
  · refine ⟨true, ?_⟩
    simp [IsaWitness.Forms.Impl.GuardedBtiStep.formCase, hr,
      IsaWitness.Forms.Impl.GuardedBtiStep.afterDecode, he,
      IsaWitness.Forms.Impl.BtiStep.decodePrefix, decodePrefix,
      IsaWitness.Forms.Impl.BtiStep.bumps, bumps,
      IsaWitness.Forms.Impl.BtiStep.seeFootprint, seeFootprint]
  · cases hc2

/-- Add/sub (shifted register), `S` = set flags, `op` = subtract: the program at non-`bad`
fields. -/
theorem addSub_prog (S op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (hbad : IsaWitness.Forms.Impl.Forms.AddSubShift.bad x = false) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.execSpec S op).prog x =
      regProg [3918, 3919, 3920] (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult S op x)
        (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint S x) := by
  simp [IsaWitness.Forms.Impl.Forms.AddSubShift.execSpec,
    IsaWitness.Forms.Impl.Forms.AddSubShift.execProg, hbad, regProg, bumps]

/-- Logical (shifted register): the program at non-`bad` operands. -/
theorem logical_prog {F : Type} (op : LogicalOp) (invert flags : Bool)
    (operands : F → IsaWitness.Forms.Impl.Forms.LogicalShift.Operands) (x : F)
    (hbad : IsaWitness.Forms.Impl.Forms.LogicalShift.bad (operands x) = false) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec op invert flags operands).prog x =
      regProg [3957]
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op invert flags (operands x))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint flags (operands x)) := by
  simp [IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec,
    IsaWitness.Forms.Impl.Forms.LogicalShift.execProg, hbad, regProg, bumps,
    IsaWitness.Forms.Impl.BtiStep.bumps, IsaWitness.Forms.Impl.Forms.LogicalShift.sites]

/-- Bitfield move (`SBFM`/`BFM`/`UBFM`): the program at well-formed fields with masks. -/
theorem bitfield_prog (extend inzero : Bool) (x : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields)
    (hw : IsaWitness.Forms.Impl.Forms.Bitfield.wrongFields x = false)
    (hm : (IsaWitness.Forms.Impl.Forms.Bitfield.masks x).isSome = true) :
    (IsaWitness.Forms.Impl.Forms.Bitfield.execSpec extend inzero).prog x =
      regProg []
        (IsaWitness.Forms.Impl.Forms.Bitfield.writeResult extend inzero x
          ((IsaWitness.Forms.Impl.Forms.Bitfield.masks x).get hm).1
          ((IsaWitness.Forms.Impl.Forms.Bitfield.masks x).get hm).2)
        (IsaWitness.Forms.Impl.Forms.Bitfield.footprint x) := by
  simp only [IsaWitness.Forms.Impl.Forms.Bitfield.execSpec,
    IsaWitness.Forms.Impl.Forms.Bitfield.execProg, hw, Bool.false_eq_true, ↓reduceIte, regProg,
    bumps, List.foldr_nil]
  split
  · rename_i h
    simp [h] at hm
  · rename_i wm tm h
    have hg : (IsaWitness.Forms.Impl.Forms.Bitfield.masks x).get hm = (wm, tm) := by simp [h]
    rw [hg]

end CertiFFI.Card.Rules.Release.Export.SvebM1b
