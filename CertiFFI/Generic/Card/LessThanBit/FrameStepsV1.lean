module
public import CertiFFI.Generic.Card.LessThanBit.FrameSteps
public import IsaWitness.Release.Export.SvebUserFrameV1
/-! # CertiFFI.Generic.Card.LessThanBit.FrameStepsV1

The `UserKeptV1` twins of `FrameSteps` (CardFrame `PreservedV1`: also `FPCR`, `DIT`, `SSBS`,
`TPIDR_EL0`, `TPIDRRO_EL0`), from `SvebUserFrameV1.regForm_userV1R`
with the arguments of `Steps.stepN`. -/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace CertiFFI.Generic.Card.LessThanBit

/-- A shifted-register logical write (shift 0) keeps `UserKeptV1`. -/
theorem logical_hWu1 (op : LogicalOp) (iv : Bool)
    (o : IsaWitness.Forms.Impl.Forms.LogicalShift.Operands)
    (h1 : o.sf = 1#1) (h2 : o.shift = 0#2) (h3 : o.imm6 = 0#6) (r : Regs) :
    UserKeptV1 r (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult op iv false o r) :=
  ⟨logical_hWu op iv o h1 h2 h3 r,
    by rw [V.logical_wr op iv o h1 h2 h3]; exact extraKept_writeX64 _ _ _⟩

/-- A shifted-register add/subtract write (no flags) keeps `UserKeptV1`. -/
theorem addSub_hWu1 (op : Bool) (x : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)
    (h1 : x.sf = 1#1) (r : Regs) :
    UserKeptV1 r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false op x r) :=
  ⟨addSub_hWu op x h1 r, by rw [V.addSub_wr op x h1]; exact extraKept_writeX64 _ _ _⟩

open IsaWitness.Forms.Impl in
/-- The UBFM (LSR #63) write keeps `UserKeptV1`. -/
theorem ubfm_hWu1 (wm tm : BitVec (Forms.LogicalImm.width U.ux)) (r : Regs) :
    UserKeptV1 r (Forms.Bitfield.writeResult false true U.ux wm tm r) :=
  ⟨ubfm_hWu wm tm r, by unfold Forms.Bitfield.writeResult; exact extraKept_writeX64 _ _ _⟩

end CertiFFI.Generic.Card.LessThanBit

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

namespace CertiFFI.Generic.Card.LessThanBit.Steps
open IsaWitness.Release.Export.SvebM1b
variable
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

variable (w : BitVec 32)
  (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
  (hbti : ∀ see : Int, ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
    ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
  (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
    ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
    (cs.prog real dd.fields).run sExec = .ok () sMid →
    ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs)
include hCL hS4 hP hClean hDraws H hcyc hs0 hfw hbti hend

/-- Word 2: `orn x12, x8, x9` (0xaa29010c#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_2 (hw : w = 0xaa29010c#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 12#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 3: `sub x13, x9, x8` (0xcb08012d#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_3 (hw : w = 0xcb08012d#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 8#5, 0#6, 9#5, 13#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := addSub_hWu1 _ _ (by decide +kernel)) (hend := hend)

/-- Word 4: `bic x8, x8, x9` (0x8a290108#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_4 (hw : w = 0x8a290108#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 5: `and x9, x13, x12` (0x8a0c01a9#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_5 (hw : w = 0x8a0c01a9#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 12#5, 0#6, 13#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 12#5, 0#6, 13#5, 9#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 6: `orn x13, x11, x10` (0xaa2a016d#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_6 (hw : w = 0xaa2a016d#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 11#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 13#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 7: `orr x8, x9, x8` (0xaa080128#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_7 (hw : w = 0xaa080128#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 8: `sub x9, x10, x11` (0xcb0b0149#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_8 (hw : w = 0xcb0b0149#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 11#5, 0#6, 10#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 11#5, 0#6, 10#5, 9#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := addSub_hWu1 _ _ (by decide +kernel)) (hend := hend)

/-- Word 9: `bic x10, x11, x10` (0x8a2a016a#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_9 (hw : w = 0x8a2a016a#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 10: `addasr x8, x9, x8` (0x8b88fd28#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_10 (hw : w = 0x8b88fd28#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 2#2, 8#5, 63#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 9#5, 8#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := addSub_hWu1 _ _ (by decide +kernel)) (hend := hend)

/-- Word 11: `and x11, x9, x13` (0x8a0d012b#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_11 (hw : w = 0x8a0d012b#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 13#5, 0#6, 9#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 13#5, 0#6, 9#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 13: `orr x10, x11, x10` (0xaa0a016a#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_13 (hw : w = 0xaa0a016a#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 10#5, 0#6, 11#5, 10#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 14: `bic x8, x8, x9` (0x8a290108#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_14 (hw : w = 0x8a290108#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 9#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 16: `orr x8, x10, x8` (0xaa080148#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_16 (hw : w = 0xaa080148#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 10#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 17: `sub x10, x13, x12` (0xcb0c01aa#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_17 (hw : w = 0xcb0c01aa#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 12#5, 0#6, 13#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 12#5, 0#6, 13#5, 10#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := addSub_hWu1 _ _ (by decide +kernel)) (hend := hend)

/-- Word 18: `orn x11, x12, x13` (0xaa2d018b#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_18 (hw : w = 0xaa2d018b#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 13#5, 0#6, 12#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 13#5, 0#6, 12#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 19: `bic x12, x12, x13` (0x8a2d018c#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_19 (hw : w = 0x8a2d018c#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 13#5, 0#6, 12#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 13#5, 0#6, 12#5, 12#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 20: `addasr x8, x10, x8` (0x8b88fd48#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_20 (hw : w = 0x8b88fd48#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := addSub_hWu1 _ _ (by decide +kernel)) (hend := hend)

/-- Word 21: `and x11, x10, x11` (0x8a0b014b#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_21 (hw : w = 0x8a0b014b#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 22: `orr x11, x11, x12` (0xaa0c016b#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_22 (hw : w = 0xaa0c016b#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 12#5, 0#6, 11#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 12#5, 0#6, 11#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 23: `bic x8, x8, x10` (0x8a2a0108#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_23 (hw : w = 0x8a2a0108#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 24: `sub x10, x14, x9` (0xcb0901ca#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_24 (hw : w = 0xcb0901ca#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Sub.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 14#5, 10#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false true ⟨1#1, 0#2, 9#5, 0#6, 14#5, 10#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := addSub_hWu1 _ _ (by decide +kernel)) (hend := hend)

/-- Word 25: `orr x8, x11, x8` (0xaa080168#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_25 (hw : w = 0xaa080168#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 11#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 11#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 26: `orn x11, x9, x14` (0xaa2e012b#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_26 (hw : w = 0xaa2e012b#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 14#5, 0#6, 9#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orn.operands ⟨1#1, 0#2, 14#5, 0#6, 9#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 27: `bic x9, x9, x14` (0x8a2e0129#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_27 (hw : w = 0x8a2e0129#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 14#5, 0#6, 9#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 14#5, 0#6, 9#5, 9#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 28: `addasr x8, x10, x8` (0x8b88fd48#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_28 (hw : w = 0x8b88fd48#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields)) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false ⟨1#1, 2#2, 8#5, 63#6, 10#5, 8#5⟩)
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_addSub_prog _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := addSub_hWu1 _ _ (by decide +kernel)) (hend := hend)

/-- Word 29: `and x11, x10, x11` (0x8a0b014b#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_29 (hw : w = 0x8a0b014b#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.And.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.And.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1#1, 0#2, 11#5, 0#6, 10#5, 11#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 30: `orr x9, x11, x9` (0xaa090169#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_30 (hw : w = 0xaa090169#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 9#5, 0#6, 11#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 9#5, 0#6, 11#5, 9#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 31: `bic x8, x8, x10` (0x8a2a0108#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_31 (hw : w = 0x8a2a0108#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_AND true false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Bic.operands ⟨1#1, 0#2, 10#5, 0#6, 8#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 32: `orr x8, x9, x8` (0xaa080128#32).  User registers kept (`UserKeptV1`). -/
theorem userV1_32 (hw : w = 0xaa080128#32) :
    UserKeptV1 s.regs t.regs := by
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := (⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields))
    (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1#1, 0#2, 8#5, 0#6, 9#5, 8#5⟩))
    (hprog := kit_btiCases_shape _ _ _ _ _ _ _ (kit_logical_prog _ _ _ _ _ (by decide +kernel)) real)
    (hbti := hbti _) (hWu1 := logical_hWu1 _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)) (hend := hend)

/-- Word 33: `lsr x0, x8, #63` (0xd37ffd00, UBFM).  User registers kept (`UserKeptV1`). -/
theorem userV1_33 (hw : w = 0xd37ffd00#32) :
    UserKeptV1 s.regs t.regs := by
  have hm : (IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).isSome = true := (by decide +kernel)
  exact regForm_userV1R I hI hCL hS4 hP hClean hDraws H hcyc hs0 _ hfw
    (D := IsaWitness.Forms.Impl.Forms.Bitfield.Ubfm.data) (hdata := rfl) (hcf := hw ▸ (by decide +kernel))
    (x := U.ux) (hx := hw ▸ (by decide +kernel))
    (Wr := IsaWitness.Forms.Impl.Forms.Bitfield.writeResult false true U.ux
      ((IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).get hm).1
      ((IsaWitness.Forms.Impl.Forms.Bitfield.masks U.ux).get hm).2)
    (hprog := kit_guardedCases_shape _ _ _ _ _ (by decide +kernel) _ _ _ (kit_bitfield_prog _ _ _ (by decide +kernel) hm) real)
    (hbti := hbti _) (hWu1 := ubfm_hWu1 _ _)
    (hend := hend)

end CertiFFI.Generic.Card.LessThanBit.Steps
