/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0WAlu
public import IsaWitness.Release.Export.TwoRunCycle
public import IsaWitness.Release.Export.TwoRunRetOff
public import IsaWitness.Release.Export.KitL1Val

/-! # `LessThanBit.CT0WAluX`: the ALU/UBFM words' decode pairing (O9b) at the `ReadyCfg` label

The decode rules ask `UserReady form` at the step start. `LtbCoreM` and `SEE = -1` give all of it
but `ImplementationParametersWellFormed` and `CensusReady` (register-only, from the card state's
`UserReadyCycle`: irqwitness's `cardMid_readyExtras`). So the word's start label here is
`ltbSX k = ltbS k` plus `ReadyCfg`; the end label is `ltbES k` as before.

`o9bX_<form>` turns one word's encoding facts into `O9bWordX k`, given the frames of `ltbIX k`
under the step's `SEE` write and its `X[Rd]` write and under `choiceOcc` changes (supplied by the
`LtbCoreM` frames of `CT0WLdpFrame` and `readyCfg_*` here). Standard axioms only. -/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Forms
namespace CertiFFI.Generic.Card.LessThanBit.CT0WAluX
set_option autoImplicit false

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The two `UserReady` fields `LtbCoreM` lacks. -/
def ReadyCfg (s : State) : Prop :=
  ImplementationParametersWellFormed s.regs ∧ CensusReady s.regs

/-- The `I` part of word `k`'s start label. -/
def ltbIX (k : Nat) (s : State) : Prop :=
  (LtbCoreM base pa pb sec r0 s ∧ (k < 33 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb)) ∧
    ReadyCfg s

/-- Word `k`'s step start label with `ReadyCfg`. -/
noncomputable def ltbSX (k : Nat) : SLab where
  lab := (ltbS base pa pb sec r0 k).lab
  sinv := fun s => ltbIX base pa pb sec r0 k s ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)

/-- **O9b, word `k`** at `ltbSX k`. -/
def O9bWordX (real : Type) [SailReal real] (k : Nat) : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbSX base pa pb sec r0 k) (ltbSX base pa pb sec r0 k)
    (ltbES base pa pb sec r0 k) Eq
    (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words k))

theorem o9bX_of_rule (real : Type) [SailReal real] (k : Nat) (ws : List Loc)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧ ws.all (fun w => !w.overlaps l) = true)
    (hrule : SPairM IsaWitness.Std.Leak.eraseValue (ltbSX base pa pb sec r0 k)
      (ltbSX base pa pb sec r0 k)
      ((⟨TwoRun.aluLab (ltbPub k) (fun p => ¬ sec p), ltbIX base pa pb sec r0 k⟩ : SLab).drop ws)
      Eq (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
      (__DecodeExecute (real := real) .__A64 (words k))) :
    O9bWordX base pa pb sec r0 real k := by
  refine SPairM.mono (SLab.Le.refl _) (SLab.Le.refl _) ?_ (fun _ _ h => h) hrule
  intro s s' h
  refine ⟨⟨fun l hl => h.1.regs l ?_, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩,
    h.2.1.1.1, h.2.2.1.1⟩
  exact List.mem_filter.mpr (hsub l hl)

theorem feat_mem (k : Nat) : Loc.field .FeatureImpl ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (by decide), rfl⟩

theorem pc_mem (k : Nat) : Loc.field ._PC ∈ ltbPub k :=
  List.mem_filter.mpr ⟨List.mem_append_left _ (by decide), rfl⟩

variable {base pa pb sec r0}

theorem halt_of (k : Nat) : ∀ s, ltbIX base pa pb sec r0 k s → haltedAt s.regs = false := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact fun s h => UserView.haltedAt_of_off h.1.1.2.2.2.2.1

theorem btype_of {k : Nat} {s : State} (h : ltbIX base pa pb sec r0 k s) :
    s.regs.PSTATE.BTYPE = 0#2 :=
  h.1.1.2.2.2.2.2.2.2.2.2.2.2.1.1

theorem ready_of {k : Nat} {f : Form} (hlt : (-1 : Int) < f.seeIndex) (hfl : f.seeFloor = none)
    {s : State} (h : ltbIX base pa pb sec r0 k s)
    (hr : s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1) :
    UserReady f s := by
  have u := h.1.1.2.2.2.2.2.1
  exact ⟨u.el0, u.aarch64, u.aa64el0, hr.2 ▸ hlt, fun k hk => (by rw [hfl] at hk; cases hk),
    u.noAArch32Above, h.2.1, u.securityEncoding, h.2.2⟩

/-! ## Frames of the start label's `I` part -/

theorem ltbIX_occ {k : Nat} (hc : SInvOccIndep (LtbCoreM base pa pb sec r0)) :
    SInvOccIndep (ltbIX base pa pb sec r0 k) :=
  fun s f h => ⟨⟨hc s f h.1.1, h.1.2⟩, h.2⟩

theorem ltbIX_seeSet {k : Nat} {s : State} (v : Int)
    (hc : LtbCoreM base pa pb sec r0 { s with regs := Register.SEE.set v s.regs })
    (hr : ReadyCfg { s with regs := Register.SEE.set v s.regs })
    (h : ltbIX base pa pb sec r0 k s) :
    ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs } :=
  ⟨⟨hc, h.1.2⟩, hr⟩

theorem ltbIX_writeX64 {k : Nat} {s : State} (d : BitVec 5) (x : BitVec 64)
    (hd : k < 33 → d.toNat ≠ 0 ∧ d.toNat ≠ 1)
    (hc : LtbCoreM base pa pb sec r0
      { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs })
    (hr : ReadyCfg { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs })
    (h : ltbIX base pa pb sec r0 k s) :
    ltbIX base pa pb sec r0 k { s with regs := Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  refine ⟨⟨hc, fun hk => ?_⟩, hr⟩
  obtain ⟨h0, h1⟩ := h.1.2 hk
  obtain ⟨a, b⟩ := hd hk
  show (Impl.Forms.AddSubShift.writeX64 d x s.regs).gpr[0] = pa ∧
    (Impl.Forms.AddSubShift.writeX64 d x s.regs).gpr[1] = pb
  rw [IsaWitness.Release.Export.KitL1.writeX64_gprA]
  exact ⟨(Vector.getElem_setIfInBounds_ne (by decide) a).trans h0,
    (Vector.getElem_setIfInBounds_ne (by decide) b).trans h1⟩

/-! ## Per-form O9b -/
variable {real : Type} [SailReal real] [SailReal.Laws real]

/-- `ADD` word: `O9bWordX k` from the encoding, field check and label frames. -/
theorem o9bX_add (k : Nat) (x : Impl.Forms.AddSubShift.Fields) (hw : words k = Impl.Forms.AddSubShift.Add.data.encode x)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rd).all (fun w => !w.overlaps l) = true)
    (hocc : SInvOccIndep (ltbIX base pa pb sec r0 k))
    (hsee : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs })
    (hX : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    O9bWordX base pa pb sec r0 real k := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine o9bX_of_rule base pa pb sec r0 real k _ hsub ?_
  rw [hw]
  exact addShift_decodeExecute_spairR (er := IsaWitness.Std.Leak.eraseValue)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hocc (halt_of k) x (fun s h => hsee _ s h) hX
    (fun s h hr => ready_of (by decide) rfl h hr)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := addShift_decode_ok x hx pc (ready_of (by decide) rfl h hr)
        (btiFault_of_btype (btype_of h))
      rw [ht] at he; cases he)

/-- `SUB` word: `O9bWordX k` from the encoding, field check and label frames. -/
theorem o9bX_sub (k : Nat) (x : Impl.Forms.AddSubShift.Fields) (hw : words k = Impl.Forms.AddSubShift.Sub.data.encode x)
    (hx : Impl.Forms.AddSubShift.bad x = false)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rd).all (fun w => !w.overlaps l) = true)
    (hocc : SInvOccIndep (ltbIX base pa pb sec r0 k))
    (hsee : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs })
    (hX : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    O9bWordX base pa pb sec r0 real k := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine o9bX_of_rule base pa pb sec r0 real k _ hsub ?_
  rw [hw]
  exact subShift_decodeExecute_spairR (er := IsaWitness.Std.Leak.eraseValue)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hocc (halt_of k) x (fun s h => hsee _ s h) hX
    (fun s h hr => ready_of (by decide) rfl h hr)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := subShift_decode_ok x hx pc (ready_of (by decide) rfl h hr)
        (btiFault_of_btype (btype_of h))
      rw [ht] at he; cases he)

/-- `AND` word: `O9bWordX k` from the encoding, field check and label frames. -/
theorem o9bX_and (k : Nat) (x : Impl.Forms.LogicalShift.And.Fields) (hw : words k = Impl.Forms.LogicalShift.And.data.encode x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.And.operands x) =
      false)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rd).all (fun w => !w.overlaps l) = true)
    (hocc : SInvOccIndep (ltbIX base pa pb sec r0 k))
    (hsee : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs })
    (hX : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    O9bWordX base pa pb sec r0 real k := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine o9bX_of_rule base pa pb sec r0 real k _ hsub ?_
  rw [hw]
  exact andShift_decodeExecute_spairR (er := IsaWitness.Std.Leak.eraseValue)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hocc (halt_of k) x (fun s h => hsee _ s h) hX
    (fun s h hr => ready_of (by decide) rfl h hr)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := andShift_decode_ok x hx pc (ready_of (by decide) rfl h hr)
        (btiFault_of_btype (btype_of h))
      rw [ht] at he; cases he)

/-- `BIC` word: `O9bWordX k` from the encoding, field check and label frames. -/
theorem o9bX_bic (k : Nat) (x : Impl.Forms.LogicalShift.Bic.Fields) (hw : words k = Impl.Forms.LogicalShift.Bic.data.encode x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Bic.operands x) =
      false)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rd).all (fun w => !w.overlaps l) = true)
    (hocc : SInvOccIndep (ltbIX base pa pb sec r0 k))
    (hsee : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs })
    (hX : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    O9bWordX base pa pb sec r0 real k := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine o9bX_of_rule base pa pb sec r0 real k _ hsub ?_
  rw [hw]
  exact bicShift_decodeExecute_spairR (er := IsaWitness.Std.Leak.eraseValue)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hocc (halt_of k) x (fun s h => hsee _ s h) hX
    (fun s h hr => ready_of (by decide) rfl h hr)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := bicShift_decode_ok x hx pc (ready_of (by decide) rfl h hr)
        (btiFault_of_btype (btype_of h))
      rw [ht] at he; cases he)

/-- `ORN` word: `O9bWordX k` from the encoding, field check and label frames. -/
theorem o9bX_orn (k : Nat) (x : Impl.Forms.LogicalShift.Orn.Fields) (hw : words k = Impl.Forms.LogicalShift.Orn.data.encode x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orn.operands x) =
      false)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rd).all (fun w => !w.overlaps l) = true)
    (hocc : SInvOccIndep (ltbIX base pa pb sec r0 k))
    (hsee : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs })
    (hX : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    O9bWordX base pa pb sec r0 real k := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine o9bX_of_rule base pa pb sec r0 real k _ hsub ?_
  rw [hw]
  exact ornShift_decodeExecute_spairR (er := IsaWitness.Std.Leak.eraseValue)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hocc (halt_of k) x (fun s h => hsee _ s h) hX
    (fun s h hr => ready_of (by decide) rfl h hr)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := ornShift_decode_ok x hx pc (ready_of (by decide) rfl h hr)
        (btiFault_of_btype (btype_of h))
      rw [ht] at he; cases he)

/-- `ORR` word: `O9bWordX k` from the encoding, field check and label frames. -/
theorem o9bX_orr (k : Nat) (x : Impl.Forms.LogicalShift.Orr.Fields) (hw : words k = Impl.Forms.LogicalShift.Orr.data.encode x)
    (hx : Impl.Forms.LogicalShift.bad (Impl.Forms.LogicalShift.Orr.operands x) =
      false)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rd).all (fun w => !w.overlaps l) = true)
    (hocc : SInvOccIndep (ltbIX base pa pb sec r0 k))
    (hsee : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs })
    (hX : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    O9bWordX base pa pb sec r0 real k := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine o9bX_of_rule base pa pb sec r0 real k _ hsub ?_
  rw [hw]
  exact orrShift_decodeExecute_spairR (er := IsaWitness.Std.Leak.eraseValue)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hocc (halt_of k) x (fun s h => hsee _ s h) hX
    (fun s h hr => ready_of (by decide) rfl h hr)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := orrShift_decode_ok x hx pc (ready_of (by decide) rfl h hr)
        (btiFault_of_btype (btype_of h))
      rw [ht] at he; cases he)

/-- `UBFM` word: `O9bWordX k` from the encoding, field check and label frames. -/
theorem o9bX_ubfm (k : Nat) (x : Impl.Forms.MaskImmediate.Fields) (hw : words k = Impl.Forms.Bitfield.Ubfm.data.encode x)
    (hw' : Impl.Forms.Bitfield.wrongFields x = false)
    (hm : (Impl.Forms.Bitfield.masks x).isSome = true)
    (hsub : ∀ l ∈ ltbPub (k + 1), l ∈ ltbPub k ∧
      (IsaWitness.Forms.Impl.LdstKit.xFp x.Rd).all (fun w => !w.overlaps l) = true)
    (hocc : SInvOccIndep (ltbIX base pa pb sec r0 k))
    (hsee : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k { s with regs := Register.SEE.set v s.regs })
    (hX : ∀ v s, ltbIX base pa pb sec r0 k s →
      ltbIX base pa pb sec r0 k
        { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rd v s.regs }) :
    O9bWordX base pa pb sec r0 real k := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  refine o9bX_of_rule base pa pb sec r0 real k _ hsub ?_
  rw [hw]
  exact ubfmShift_decodeExecute_spairR (er := IsaWitness.Std.Leak.eraseValue)
    (R := fun s => s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)
    (feat_mem k) (pc_mem k) hocc (halt_of k) x (fun s h => hsee _ s h) hX
    (fun s h hr => ready_of (by decide) rfl h hr)
    (fun pc s e t h hr he => by
      obtain ⟨t', ht⟩ := ubfm_decode_ok x hw' hm pc (ready_of (by decide) rfl h hr)
        (btiFault_of_btype (btype_of h))
      rw [ht] at he; cases he)

end CertiFFI.Generic.Card.LessThanBit.CT0WAluX
