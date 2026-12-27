/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Cond
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrameV1
/-!
# IsaWitness.Release.Export.KitL1Frame

Card kit lane L1 (Doug D1999): the L1 forms' frame facts for `PreservedV1`, over sve-byte's
`SvebUserFrameV1` (`ExtraKept`: FPCR, `PSTATE.DIT`, `PSTATE.SSBS`, TLS; `UserKeptV1`: `UserKept`
and `ExtraKept`).

* `ExtraKept r (Wr r)` for every L1 write, flags or not (`hWx` of `regForm_extraR`):
  `addSubImm_hWx`, `logicalImm_hWx`, `moveWide_hWx`, `addrRel_hWx`, `addSub_hWx`, `logical_hWx`
  (from `extraKept_setNZCV`, `extraKept_ifNZCV`, `extraKept_writeDst`, `extraKept_writeX64S`).
  The flag writers' N/Z/C/V are `regForm_nzcv`'s (`UserKept` keeps the flags, so those forms take
  `ExtraKept` here and the rest from `regForm_nzcv`).
* `UserKeptV1 r (Wr r)` for the flag-free writes to a GPR (`hWu1` of `regForm_userV1R`):
  `moveWide_hWu1`, `addrRel_hWu1`, `addSub_hWu1`, `logical_hWu1`, and `addSubImm_hWu1` /
  `logicalImm_hWu1` when `Rd ≠ 31` (`Rd = 31` without flags writes SP).
* Conditional select: `selPost_extra`, `selPost_userV1`; `btiForm_userV1` (a BTI-split form's
  cycle keeps `UserKeptV1` when `btiForm_core`'s relation does); `condSel_userV1`.
-/
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

theorem extraKept_setNZCV (f : BitVec 4) (r : Regs) :
    ExtraKept r (Forms.AddSubImm.setNZCV f r) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem extraKept_ifNZCV (b : Bool) (f : BitVec 4) (r : Regs) :
    ExtraKept r (if b then Forms.AddSubImm.setNZCV f r else r) := by
  cases b
  · exact extraKept_refl r
  · exact extraKept_setNZCV f r

theorem extraKept_writeDst (S : Bool) (Rd : BitVec 5) (v : BitVec 64) (r : Regs) :
    ExtraKept r (Forms.AddSubImm.writeDst S Rd v r) := by
  unfold Forms.AddSubImm.writeDst
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem extraKept_writeX64S (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    ExtraKept r (Forms.AddSubShift.writeX64 d v r) :=
  extraKept_writeX64 d v r

theorem addSubImm_hWx (S op : Bool) (x : Forms.AddSubImm.Fields) (r : Regs) :
    ExtraKept r (Forms.AddSubImm.writeResult S op x r) :=
  extraKept_trans (extraKept_ifNZCV _ _ r) (extraKept_writeDst _ _ _ _)

theorem logicalImm_hWx {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) (r : Regs) :
    ExtraKept r (Forms.LogicalImm.resultRegs op setFlags dst src mask r) :=
  extraKept_trans (extraKept_ifNZCV _ _ r) (extraKept_writeDst _ _ _ _)

theorem moveWide_hWx (op : MoveWideOp) (x : Forms.MoveWide.Fields) (r : Regs) :
    ExtraKept r (Forms.MoveWide.writeResult op x r) := by
  obtain ⟨hP, -, -, hF, -, hT, hTr⟩ := moveWide_kept op x r
  exact ⟨hF, by rw [hP], by rw [hP], hT, hTr⟩

theorem addrRel_hWx (page : Bool) (o : Forms.AddressRelative.Operands) (r : Regs) :
    ExtraKept r (Forms.AddSubShift.writeX64 o.Rd (Forms.AddressRelative.value page o r) r) :=
  extraKept_writeX64S _ _ _

theorem addSub_hWx (S op : Bool) (x : Forms.AddSubShift.Fields) (r : Regs) :
    ExtraKept r (Forms.AddSubShift.writeResult S op x r) :=
  extraKept_trans (extraKept_ifNZCV _ _ r) (extraKept_writeX64S _ _ _)

theorem logical_hWx (op : LogicalOp) (inv flags : Bool) (x : Forms.LogicalShift.Operands)
    (r : Regs) : ExtraKept r (Forms.LogicalShift.writeResult op inv flags x r) :=
  extraKept_trans (extraKept_ifNZCV _ _ r) (extraKept_writeX64S _ _ _)

theorem selPost_extra {incr invt : Bool} {o : Forms.Conditional.Operands} {a b : Regs}
    (h : SelPost incr invt o a b) : ExtraKept a b := by
  obtain ⟨-, -, -, hP, -, -, hF, -, hT, hTr⟩ := h
  exact ⟨hF, by rw [hP], by rw [hP], hT, hTr⟩

/-! ## Flag-free writes keep `UserKeptV1` -/

theorem userKeptV1_writeX64S (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    UserKeptV1 r (Forms.AddSubShift.writeX64 d v r) :=
  ⟨userKept_writeX64 d v r, extraKept_writeX64 d v r⟩

theorem moveWide_hWu1 (op : MoveWideOp) (x : Forms.MoveWide.Fields) (r : Regs) :
    UserKeptV1 r (Forms.MoveWide.writeResult op x r) :=
  userKeptV1_writeX64S _ _ _

theorem addrRel_hWu1 (page : Bool) (o : Forms.AddressRelative.Operands) (r : Regs) :
    UserKeptV1 r (Forms.AddSubShift.writeX64 o.Rd (Forms.AddressRelative.value page o r) r) :=
  userKeptV1_writeX64S _ _ _

theorem addSub_hWu1 (op : Bool) (x : Forms.AddSubShift.Fields) (r : Regs) :
    UserKeptV1 r (Forms.AddSubShift.writeResult false op x r) :=
  userKeptV1_writeX64S _ _ _

theorem logical_hWu1 (op : LogicalOp) (inv : Bool) (x : Forms.LogicalShift.Operands)
    (r : Regs) : UserKeptV1 r (Forms.LogicalShift.writeResult op inv false x r) :=
  userKeptV1_writeX64S _ _ _

/-- `writeDst` without flags to a GPR (`Rd ≠ 31`; `Rd = 31` writes SP) keeps `UserKeptV1`. -/
theorem userKeptV1_writeDst (Rd : BitVec 5) (v : BitVec 64) (r : Regs) (h : Rd.toNat < 31) :
    UserKeptV1 r (Forms.AddSubImm.writeDst false Rd v r) := by
  unfold Forms.AddSubImm.writeDst
  simp only [h, ↓reduceDIte]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

theorem addSubImm_hWu1 (op : Bool) (x : Forms.AddSubImm.Fields) (h : x.Rd.toNat < 31)
    (r : Regs) : UserKeptV1 r (Forms.AddSubImm.writeResult false op x r) :=
  userKeptV1_writeDst _ _ r h

theorem logicalImm_hWu1 {n : Nat} (op : LogicalOp) (dst src : BitVec 5) (mask : BitVec n)
    (h : dst.toNat < 31) (r : Regs) :
    UserKeptV1 r (Forms.LogicalImm.resultRegs op false dst src mask r) :=
  userKeptV1_writeDst _ _ r h

theorem selPost_userV1 {incr invt : Bool} {o : Forms.Conditional.Operands} {a b : Regs}
    (h : SelPost incr invt o a b) : UserKeptV1 a b := by
  have hx := selPost_extra h
  obtain ⟨-, -, -, hP, hS, hZ, -⟩ := h
  exact ⟨⟨hS, by rw [hP], by rw [hP], by rw [hP], by rw [hP], by rw [hP], fun i => by rw [hZ]⟩,
    hx⟩

/-! ## Cycles -/

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv IsaWitness.Std.BtiStep

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **A BTI-split form's cycle keeps `UserKeptV1`** when its relation `R` does
(`btiForm_core`'s premises; the prefix keeps `PSTATE`, `reach_regs`). -/
theorem btiForm_userV1
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (P0 : Prog) (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, BtiShape see ks P0 (c.prog real x))
    (R : Regs → Regs → Prop)
    (hP0 : ∀ s' : State, ∃ t0, P0.run s' = .ok () t0 ∧ R s'.regs t0.regs ∧ t0.mem = s'.mem)
    (hR : ∀ a b : Regs, R a b → b._PC = a._PC ∧
      Register.__BranchTaken.get b = Register.__BranchTaken.get a ∧ b.PSTATE.EL = a.PSTATE.EL)
    (hRu : ∀ a b : Regs, R a b → UserKeptV1 a b)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs := by
  obtain ⟨sExec, ⟨_, _, hre⟩, hp, hEL, -, -, b, hb, ha⟩ := btiForm_core I hI hCL hS4 hP hClean
    hDraws H hcyc hs0 w hfw f D hdata hcf see ks P0 x hx hprog R hP0 hR hbti hend
  have hU := hRu _ _ hb
  exact ⟨userKept_trans (userKept_of_proj hp hs0 hEL)
      (userKept_trans (userKept_see see _) (userKept_trans hU.1 (userKept_of_endAgree ha))),
    extraKept_trans (extraKept_of_prefix hp (reach_regs hS4 H hre).2.2)
      (extraKept_trans (extraKept_see see _) (extraKept_trans hU.2 (extraKept_of_endAgree ha)))⟩

/-- **A conditional-select cycle keeps `UserKeptV1`** (`condSel_user`'s premises). -/
theorem condSel_userV1
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (incr invt : Bool)
    (o : IsaWitness.Forms.Impl.Forms.Conditional.Operands)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, SelShape see ks incr invt o (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs :=
  btiForm_userV1 I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw f D hdata hcf see ks
    (IsaWitness.Forms.Impl.Forms.Conditional.execProg (.select incr invt) o) x hx hprog
    (SelPost incr invt o) (condSel_run incr invt o)
    (fun _ _ h => ⟨h.2.1, h.2.2.1, congrArg ProcState.EL h.2.2.2.1⟩)
    (fun _ _ h => selPost_userV1 h) hbti hend

end CertiFFI.Card.Rules.Release.Export.KitL1
