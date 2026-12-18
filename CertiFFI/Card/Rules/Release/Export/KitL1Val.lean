/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Step
public import CertiFFI.Card.Rules.Release.Export.KitL1Prog
/-!
# IsaWitness.Release.Export.KitL1Val

Card kit lane L1 (Doug D1999), piece P4: per-form write packages for `regForm_user` /
`regForm_nzcv`. For each form, at every field (no per-word side condition beyond the form's own):
`hW` (PC, `__BranchTaken`, EL kept), `hWg` (the GPR write, as a value over the user view),
`hWf` (the flags: set from the result with `S`, kept without), `hK` (`SP_EL0`, the vector file,
`FPCR`, `FPSR`, TLS kept, when the write does not target SP).

* destination/flag writes: `writeDst_*`, `writeX64_gprA`/`writeX64_kept` (`31` discards),
  `flagWrite_*` (`writeX64` after an optional `setNZCV`), `userNZCV` (the user view's flags as
  `setNZCV`'s argument), `userNZCV_bits`, `projRegs_nzcv`, `hWf_keep` (a `PSTATE`-keeping write
  meets `hWf` with `G = userNZCV`: the flag-free forms keep N/Z/C/V);
* GPR-only values: `gprVec` (the user view's GPRs as a GPR file), `hWg_of_gpr` (a GPR-file
  `hWg` gives `regForm_user`'s), `rd64G`/`rd32G`, `onGpr` (a register file with only the GPRs
  set; the shifted forms' results read nothing else: `addSub_onGpr`, `logical_onGpr`, `rfl`);
* ADD/SUB (immediate): `addSubImmU` (over the user view: `Rn = 31` reads SP), `addSubImm_result`,
  `addSubImm_hW`, `addSubImm_hWg`, `addSubImm_hWf` (`S`), `addSubImm_hWf_keep` (no `S`),
  `addSubImm_hK` (unless `Rd = 31` without `S`, which writes SP);
* MOVZ/MOVN/MOVK: `moveWideG`, `moveWide_hWg`, `moveWide_hW`, `moveWide_kept`;
* ADR/ADRP: `addrRelU` (from the instruction's own PC), `addrRel_hWg`;
* logical (immediate): `logicalImmG`, `logicalImm_hWg`, `logicalImm_hW`, `logicalImm_hWf`,
  `logicalImm_kept`;
* shifted-register ADD/SUB and logical, any shift amount and width: `addSub_hWgA`,
  `addSub_hWf_keep`, `addSub_hWf`, `logical_hWgA`, `logical_hWf_keep`, `logical_hWf`.

The explicit bit-level values (`AddWithCarry` sums and flags, 32-bit zero-extension, shifts) are
P5.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
set_option autoImplicit false

/-! ## Destination and flag writes -/

theorem writeDst_gpr (S : Bool) (Rd : BitVec 5) (v : BitVec 64) (r : Regs) :
    (Forms.AddSubImm.writeDst S Rd v r).gpr = r.gpr.setIfInBounds Rd.toNat v := by
  unfold Forms.AddSubImm.writeDst
  split
  · rename_i h; simp [Vector.setIfInBounds, Array.setIfInBounds, h]
  · rename_i h
    have : r.gpr.setIfInBounds Rd.toNat v = r.gpr := by
      simp [Vector.setIfInBounds, Array.setIfInBounds, h]
    rw [this]; split <;> rfl

theorem writeDst_hW (S : Bool) (Rd : BitVec 5) (v : BitVec 64) (r : Regs) :
    (Forms.AddSubImm.writeDst S Rd v r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.AddSubImm.writeDst S Rd v r) =
        Register.__BranchTaken.get r ∧
      (Forms.AddSubImm.writeDst S Rd v r).PSTATE = r.PSTATE := by
  unfold Forms.AddSubImm.writeDst
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem writeDst_kept (S : Bool) (Rd : BitVec 5) (v : BitVec 64) (r : Regs)
    (h : Rd.toNat < 31 ∨ S = true) :
    (Forms.AddSubImm.writeDst S Rd v r).SP_EL0 = r.SP_EL0 ∧
      (Forms.AddSubImm.writeDst S Rd v r)._Z = r._Z ∧
      (Forms.AddSubImm.writeDst S Rd v r).FPCR = r.FPCR ∧
      (Forms.AddSubImm.writeDst S Rd v r).FPSR = r.FPSR ∧
      (Forms.AddSubImm.writeDst S Rd v r).bank_BitVec_64 .TPIDR_EL0 =
        r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.AddSubImm.writeDst S Rd v r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 := by
  unfold Forms.AddSubImm.writeDst
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i hd
    have hS : S = true := h.resolve_left hd
    subst hS
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The user view's flags, as `setNZCV`'s argument (`N Z C V`, high to low). -/
def userNZCV (u : UserRegs) : BitVec 4 := u.n +++ u.z +++ u.c +++ u.v

theorem userNZCV_bits (u : UserRegs) :
    Sail.BitVec.extractLsb (userNZCV u) 3 3 = u.n ∧
      Sail.BitVec.extractLsb (userNZCV u) 2 2 = u.z ∧
      Sail.BitVec.extractLsb (userNZCV u) 1 1 = u.c ∧
      Sail.BitVec.extractLsb (userNZCV u) 0 0 = u.v := by
  unfold userNZCV
  generalize u.n = a, u.z = b, u.c = c, u.v = d
  have h1 : ∀ e : BitVec 1, e = 0#1 ∨ e = 1#1 := by
    intro e; rcases e with ⟨⟨k, hk⟩⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h1 a with rfl | rfl <;> rcases h1 b with rfl | rfl <;> rcases h1 c with rfl | rfl <;>
    rcases h1 d with rfl | rfl <;> decide

/-- At EL0 the user view's flags are `PSTATE`'s. -/
theorem projRegs_nzcv (m : IsaWitness.Std.State) (h : m.regs.PSTATE.EL = 0#2) :
    (projRegs m).n = m.regs.PSTATE.N ∧ (projRegs m).z = m.regs.PSTATE.Z ∧
      (projRegs m).c = m.regs.PSTATE.C ∧ (projRegs m).v = m.regs.PSTATE.V := by
  simp [projRegs, h]

/-- A write that keeps `PSTATE` meets `regForm_nzcv`'s `hWf` with `G = userNZCV`. -/
theorem hWf_keep (Wr : Regs → Regs) (hP : ∀ r, (Wr r).PSTATE = r.PSTATE) (m : IsaWitness.Std.State)
    (h : m.regs.PSTATE.EL = 0#2) :
    (Wr m.regs).PSTATE.N = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 3 3 ∧
      (Wr m.regs).PSTATE.Z = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 2 2 ∧
      (Wr m.regs).PSTATE.C = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 1 1 ∧
      (Wr m.regs).PSTATE.V = Sail.BitVec.extractLsb (userNZCV (projRegs m)) 0 0 := by
  obtain ⟨b3, b2, b1, b0⟩ := userNZCV_bits (projRegs m)
  obtain ⟨u3, u2, u1, u0⟩ := projRegs_nzcv m h
  rw [hP, b3, b2, b1, b0, u3, u2, u1, u0]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## ADD/SUB (immediate) -/

/-- Operand 1 over the user view: SP for `Rn = 31`, else `Xn`. -/
def op64U (Rn : BitVec 5) (u : UserRegs) : BitVec 64 :=
  if h : Rn.toNat < 31 then u.gpr ⟨Rn.toNat, h⟩ else u.sp

/-- ADD/SUB (immediate)'s value (zero-extended for `sf = 0`) and flags, over the user view. -/
def addSubImmU (op : Bool) (x : Forms.AddSubImm.Fields) (u : UserRegs) : BitVec 64 × BitVec 4 :=
  if x.sf = 1#1 then
    let rr := AddWithCarry (op64U x.Rn u)
      (Forms.AddSubImm.opnd2 op (Forms.AddSubImm.immOf x.imm12 x.sh)) (Forms.AddSubImm.cin op)
    (rr.1, rr.2)
  else
    let rr := AddWithCarry (BitVec.setWidth 32 (op64U x.Rn u))
      (Forms.AddSubImm.opnd2 op (Forms.AddSubImm.immOf32 x.imm12 x.sh)) (Forms.AddSubImm.cin op)
    (Sail.BitVec.zeroExtend rr.1 64, rr.2)

theorem addSubImm_result (S op : Bool) (x : Forms.AddSubImm.Fields) (m : IsaWitness.Std.State) :
    Forms.AddSubImm.result S op x m.regs = addSubImmU op x (projRegs m) := by
  have h64 : Forms.AddSubImm.op64 x.Rn m.regs = op64U x.Rn (projRegs m) := by
    unfold Forms.AddSubImm.op64 op64U; split <;> rfl
  unfold Forms.AddSubImm.result addSubImmU Forms.AddSubImm.op32
  rw [h64]

/-- The register write of ADD/SUB (immediate) keeps PC, `__BranchTaken` and EL. -/
theorem addSubImm_hW (S op : Bool) (x : Forms.AddSubImm.Fields) (r : Regs) :
    (Forms.AddSubImm.writeResult S op x r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.AddSubImm.writeResult S op x r) =
        Register.__BranchTaken.get r ∧
      (Forms.AddSubImm.writeResult S op x r).PSTATE.EL = r.PSTATE.EL := by
  obtain ⟨h1, h2, h3⟩ := writeDst_hW S x.Rd (Forms.AddSubImm.result S op x r).1
    (if S then Forms.AddSubImm.setNZCV (Forms.AddSubImm.result S op x r).2 r else r)
  unfold Forms.AddSubImm.writeResult
  rw [h1, h2, h3]
  cases S <;> exact ⟨rfl, rfl, rfl⟩

/-- ADD/SUB (immediate)'s GPR write, as a value over the user view. -/
theorem addSubImm_hWg (S op : Bool) (x : Forms.AddSubImm.Fields) (m : IsaWitness.Std.State)
    (_ : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubImm.writeResult S op x m.regs).gpr =
      m.regs.gpr.setIfInBounds x.Rd.toNat (addSubImmU op x (projRegs m)).1 := by
  unfold Forms.AddSubImm.writeResult
  rw [writeDst_gpr, addSubImm_result]
  cases S <;> rfl

/-- With `S`, the flags are the result's (`ADDS`/`SUBS`/`CMP`/`CMN`). -/
theorem addSubImm_hWf (op : Bool) (x : Forms.AddSubImm.Fields) (m : IsaWitness.Std.State)
    (_ : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubImm.writeResult true op x m.regs).PSTATE.N =
        Sail.BitVec.extractLsb (addSubImmU op x (projRegs m)).2 3 3 ∧
      (Forms.AddSubImm.writeResult true op x m.regs).PSTATE.Z =
        Sail.BitVec.extractLsb (addSubImmU op x (projRegs m)).2 2 2 ∧
      (Forms.AddSubImm.writeResult true op x m.regs).PSTATE.C =
        Sail.BitVec.extractLsb (addSubImmU op x (projRegs m)).2 1 1 ∧
      (Forms.AddSubImm.writeResult true op x m.regs).PSTATE.V =
        Sail.BitVec.extractLsb (addSubImmU op x (projRegs m)).2 0 0 := by
  have hP := (writeDst_hW true x.Rd (Forms.AddSubImm.result true op x m.regs).1
    (Forms.AddSubImm.setNZCV (Forms.AddSubImm.result true op x m.regs).2 m.regs)).2.2
  unfold Forms.AddSubImm.writeResult
  simp only [ite_true]
  rw [hP, addSubImm_result]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Without `S`, the flags are kept (`ADD`/`SUB`), as `hWf` with `G = userNZCV`. -/
theorem addSubImm_hWf_keep (op : Bool) (x : Forms.AddSubImm.Fields) (m : IsaWitness.Std.State)
    (h : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubImm.writeResult false op x m.regs).PSTATE.N =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 3 3 ∧
      (Forms.AddSubImm.writeResult false op x m.regs).PSTATE.Z =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 2 2 ∧
      (Forms.AddSubImm.writeResult false op x m.regs).PSTATE.C =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 1 1 ∧
      (Forms.AddSubImm.writeResult false op x m.regs).PSTATE.V =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 0 0 :=
  hWf_keep (Forms.AddSubImm.writeResult false op x)
    (fun r => (writeDst_hW false x.Rd _ r).2.2) m h

/-- ADD/SUB (immediate) keeps `SP_EL0`, the vector file, `FPCR`, `FPSR` and TLS unless it writes
SP (`Rd = 31` without `S`). -/
theorem addSubImm_hK (S op : Bool) (x : Forms.AddSubImm.Fields)
    (h : x.Rd.toNat < 31 ∨ S = true) (r : Regs) :
    (Forms.AddSubImm.writeResult S op x r).SP_EL0 = r.SP_EL0 ∧
      (Forms.AddSubImm.writeResult S op x r)._Z = r._Z ∧
      (Forms.AddSubImm.writeResult S op x r).FPCR = r.FPCR ∧
      (Forms.AddSubImm.writeResult S op x r).FPSR = r.FPSR ∧
      (Forms.AddSubImm.writeResult S op x r).bank_BitVec_64 .TPIDR_EL0 =
        r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.AddSubImm.writeResult S op x r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := writeDst_kept S x.Rd (Forms.AddSubImm.result S op x r).1
    (if S then Forms.AddSubImm.setNZCV (Forms.AddSubImm.result S op x r).2 r else r) h
  unfold Forms.AddSubImm.writeResult
  rw [k1, k2, k3, k4, k5, k6]
  cases S <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## GPR-only values -/

/-- The user view's GPRs as the model's GPR file. -/
def gprVec (u : UserRegs) : Vector (BitVec 64) 31 := Vector.ofFn u.gpr

theorem gprVec_projRegs (m : IsaWitness.Std.State) : gprVec (projRegs m) = m.regs.gpr := by
  apply Vector.ext; intro i hi; simp [gprVec, projRegs]

/-- A GPR-file write `Fg` (as `regForm_gprR`'s `hWg`) meets `regForm_user`'s `hWg` with
`F = Fg ∘ gprVec`. -/
theorem hWg_of_gpr (Wr : Regs → Regs) (d : Nat) (Fg : Vector (BitVec 64) 31 → BitVec 64)
    (h : ∀ r : Regs, (Wr r).gpr = r.gpr.setIfInBounds d (Fg r.gpr)) (m : IsaWitness.Std.State)
    (_ : m.regs.PSTATE.EL = 0#2) :
    (Wr m.regs).gpr = m.regs.gpr.setIfInBounds d (Fg (gprVec (projRegs m))) := by
  rw [h, gprVec_projRegs]

/-- `Xn` (or `XZR` for `31`) from a GPR file: `AddSubShift.rd64` reads only the GPRs. -/
def rd64G (n : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec 64 :=
  if n.toNat = 31 then 0#64 else g[n.toNat]?.getD 0

/-- `Wn` (or `WZR`) from a GPR file. -/
def rd32G (n : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec 32 :=
  if n.toNat = 31 then 0#32 else BitVec.extractLsb 31 0 (g[n.toNat]?.getD 0)

theorem rd64_G (n : BitVec 5) (r : Regs) : Forms.AddSubShift.rd64 n r = rd64G n r.gpr := rfl
theorem rd32_G (n : BitVec 5) (r : Regs) : Forms.AddSubShift.rd32 n r = rd32G n r.gpr := rfl

/-! ## `writeX64` (no SP target: `31` discards) -/

theorem writeX64_gprA (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    (Forms.AddSubShift.writeX64 d v r).gpr = r.gpr.setIfInBounds d.toNat v := by
  unfold Forms.AddSubShift.writeX64
  split
  · rename_i h; simp [Vector.setIfInBounds, Array.setIfInBounds, h]
  · rfl

theorem writeX64_kept (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    (Forms.AddSubShift.writeX64 d v r).PSTATE = r.PSTATE ∧
      (Forms.AddSubShift.writeX64 d v r).SP_EL0 = r.SP_EL0 ∧
      (Forms.AddSubShift.writeX64 d v r)._Z = r._Z ∧
      (Forms.AddSubShift.writeX64 d v r).FPCR = r.FPCR ∧
      (Forms.AddSubShift.writeX64 d v r).FPSR = r.FPSR ∧
      (Forms.AddSubShift.writeX64 d v r).bank_BitVec_64 .TPIDR_EL0 =
        r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.AddSubShift.writeX64 d v r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 := by
  unfold Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## MOVZ / MOVN / MOVK -/

/-- The move-wide value from a GPR file (`MOVK` reads the old `Rd`). -/
def moveWideG (op : MoveWideOp) (x : Forms.MoveWide.Fields) (g : Vector (BitVec 64) 31) :
    BitVec 64 :=
  if x.sf = 1#1 then Forms.MoveWide.moveResult op x.hw x.imm (rd64G x.Rd g)
  else Sail.BitVec.zeroExtend (Forms.MoveWide.moveResult op x.hw x.imm (rd32G x.Rd g)) 64

theorem moveWide_hWg (op : MoveWideOp) (x : Forms.MoveWide.Fields) (r : Regs) :
    (Forms.MoveWide.writeResult op x r).gpr =
      r.gpr.setIfInBounds x.Rd.toNat (moveWideG op x r.gpr) :=
  writeX64_gprA _ _ _

theorem moveWide_hW (op : MoveWideOp) (x : Forms.MoveWide.Fields) (r : Regs) :
    (Forms.MoveWide.writeResult op x r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.MoveWide.writeResult op x r) =
        Register.__BranchTaken.get r ∧
      (Forms.MoveWide.writeResult op x r).PSTATE.EL = r.PSTATE.EL :=
  SvebM1b.writeX64_hW _ _ _

theorem moveWide_kept (op : MoveWideOp) (x : Forms.MoveWide.Fields) (r : Regs) :
    (Forms.MoveWide.writeResult op x r).PSTATE = r.PSTATE ∧
      (Forms.MoveWide.writeResult op x r).SP_EL0 = r.SP_EL0 ∧
      (Forms.MoveWide.writeResult op x r)._Z = r._Z ∧
      (Forms.MoveWide.writeResult op x r).FPCR = r.FPCR ∧
      (Forms.MoveWide.writeResult op x r).FPSR = r.FPSR ∧
      (Forms.MoveWide.writeResult op x r).bank_BitVec_64 .TPIDR_EL0 =
        r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.MoveWide.writeResult op x r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 :=
  writeX64_kept _ _ _

/-! ## ADR / ADRP -/

/-- The ADR/ADRP value from the instruction's own PC. -/
def addrRelU (page : Bool) (o : Forms.AddressRelative.Operands) (u : UserRegs) : BitVec 64 :=
  (if page then BitVec.updateSubrange u.pc 11 0 0#12 else u.pc) +
    Forms.AddressRelative.displacement page o

theorem addrRel_hWg (page : Bool) (o : Forms.AddressRelative.Operands) (m : IsaWitness.Std.State)
    (h : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubShift.writeX64 o.Rd (Forms.AddressRelative.value page o m.regs) m.regs).gpr =
      m.regs.gpr.setIfInBounds o.Rd.toNat (addrRelU page o (projRegs m)) := by
  rw [writeX64_gprA]
  have hpc : (projRegs m).pc = m.regs._PC := by simp [projRegs, h]
  simp only [addrRelU, hpc, Forms.AddressRelative.value]

/-! ## Logical (immediate) -/

/-- The logical-immediate operand from a GPR file. -/
def logicalOperandG (n : Nat) (src : BitVec 5) (g : Vector (BitVec 64) 31) : BitVec n :=
  if n = 64 then BitVec.castWidth (rd64G src g) else BitVec.castWidth (rd32G src g)

/-- The logical-immediate result at width `n`, from a GPR file. -/
def logicalImmG {n : Nat} (op : LogicalOp) (src : BitVec 5) (mask : BitVec n)
    (g : Vector (BitVec 64) 31) : BitVec n :=
  Forms.LogicalImm.applyOp op (logicalOperandG n src g) mask

theorem logicalImm_hWg {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) (r : Regs) :
    (Forms.LogicalImm.resultRegs op setFlags dst src mask r).gpr =
      r.gpr.setIfInBounds dst.toNat
        (Sail.BitVec.zeroExtend (logicalImmG op src mask r.gpr) 64) := by
  unfold Forms.LogicalImm.resultRegs
  rw [writeDst_gpr]
  cases setFlags <;> rfl

theorem logicalImm_hW {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) (r : Regs) :
    (Forms.LogicalImm.resultRegs op setFlags dst src mask r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.LogicalImm.resultRegs op setFlags dst src mask r) =
        Register.__BranchTaken.get r ∧
      (Forms.LogicalImm.resultRegs op setFlags dst src mask r).PSTATE.EL = r.PSTATE.EL := by
  unfold Forms.LogicalImm.resultRegs
  obtain ⟨h1, h2, h3⟩ := writeDst_hW setFlags dst (Sail.BitVec.zeroExtend
    (Forms.LogicalImm.applyOp op (Forms.LogicalImm.operand n src r) mask) 64)
    (if setFlags then Forms.AddSubImm.setNZCV (Forms.LogicalImm.flags
      (Forms.LogicalImm.applyOp op (Forms.LogicalImm.operand n src r) mask)) r else r)
  rw [h1, h2, h3]
  cases setFlags <;> exact ⟨rfl, rfl, rfl⟩

/-- With `setFlags` (`ANDS`/`TST`), the flags are the result's (`N` = top bit, `Z`, `C = V = 0`). -/
theorem logicalImm_hWf {n : Nat} (op : LogicalOp) (dst src : BitVec 5) (mask : BitVec n)
    (m : IsaWitness.Std.State) (_ : m.regs.PSTATE.EL = 0#2) :
    (Forms.LogicalImm.resultRegs op true dst src mask m.regs).PSTATE.N = Sail.BitVec.extractLsb
        (Forms.LogicalImm.flags (logicalImmG op src mask (gprVec (projRegs m)))) 3 3 ∧
      (Forms.LogicalImm.resultRegs op true dst src mask m.regs).PSTATE.Z = Sail.BitVec.extractLsb
        (Forms.LogicalImm.flags (logicalImmG op src mask (gprVec (projRegs m)))) 2 2 ∧
      (Forms.LogicalImm.resultRegs op true dst src mask m.regs).PSTATE.C = Sail.BitVec.extractLsb
        (Forms.LogicalImm.flags (logicalImmG op src mask (gprVec (projRegs m)))) 1 1 ∧
      (Forms.LogicalImm.resultRegs op true dst src mask m.regs).PSTATE.V = Sail.BitVec.extractLsb
        (Forms.LogicalImm.flags (logicalImmG op src mask (gprVec (projRegs m)))) 0 0 := by
  unfold Forms.LogicalImm.resultRegs
  rw [(writeDst_hW _ _ _ _).2.2, gprVec_projRegs]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem logicalImm_kept {n : Nat} (op : LogicalOp) (setFlags : Bool) (dst src : BitVec 5)
    (mask : BitVec n) (h : dst.toNat < 31 ∨ setFlags = true) (r : Regs) :
    (Forms.LogicalImm.resultRegs op setFlags dst src mask r).SP_EL0 = r.SP_EL0 ∧
      (Forms.LogicalImm.resultRegs op setFlags dst src mask r)._Z = r._Z ∧
      (Forms.LogicalImm.resultRegs op setFlags dst src mask r).FPCR = r.FPCR ∧
      (Forms.LogicalImm.resultRegs op setFlags dst src mask r).FPSR = r.FPSR ∧
      (Forms.LogicalImm.resultRegs op setFlags dst src mask r).bank_BitVec_64 .TPIDR_EL0 =
        r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.LogicalImm.resultRegs op setFlags dst src mask r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 := by
  unfold Forms.LogicalImm.resultRegs
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := writeDst_kept setFlags dst (Sail.BitVec.zeroExtend
    (Forms.LogicalImm.applyOp op (Forms.LogicalImm.operand n src r) mask) 64)
    (if setFlags then Forms.AddSubImm.setNZCV (Forms.LogicalImm.flags
      (Forms.LogicalImm.applyOp op (Forms.LogicalImm.operand n src r) mask)) r else r) h
  rw [k1, k2, k3, k4, k5, k6]
  cases setFlags <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Shifted-register ADD/SUB and logical (any shift, any width) -/

/-- The register file with GPRs `g` and every other register at its default: the shifted forms'
results read only the GPRs (`rd64`/`rd32`), so they are values of `g`. -/
def onGpr (g : Vector (BitVec 64) 31) : Regs := { (default : Regs) with gpr := g }

theorem addSub_onGpr (S op : Bool) (x : Forms.AddSubShift.Fields) (r : Regs) :
    Forms.AddSubShift.result S op x r = Forms.AddSubShift.result S op x (onGpr r.gpr) := rfl

theorem logical_onGpr (op : LogicalOp) (inv : Bool) (x : Forms.LogicalShift.Operands) (r : Regs) :
    Forms.LogicalShift.result op inv x r = Forms.LogicalShift.result op inv x (onGpr r.gpr) := rfl

private theorem setNZCV_kept (f : BitVec 4) (r : Regs) :
    (Forms.AddSubImm.setNZCV f r).gpr = r.gpr ∧ (Forms.AddSubImm.setNZCV f r)._PC = r._PC ∧
      Register.__BranchTaken.get (Forms.AddSubImm.setNZCV f r) = Register.__BranchTaken.get r ∧
      (Forms.AddSubImm.setNZCV f r).PSTATE.EL = r.PSTATE.EL ∧
      (Forms.AddSubImm.setNZCV f r).SP_EL0 = r.SP_EL0 ∧ (Forms.AddSubImm.setNZCV f r)._Z = r._Z ∧
      (Forms.AddSubImm.setNZCV f r).FPCR = r.FPCR ∧ (Forms.AddSubImm.setNZCV f r).FPSR = r.FPSR ∧
      (Forms.AddSubImm.setNZCV f r).bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Forms.AddSubImm.setNZCV f r).bank_BitVec_64 .TPIDRRO_EL0 =
        r.bank_BitVec_64 .TPIDRRO_EL0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `writeX64` after an optional flag write: PC, `__BranchTaken`, EL kept. -/
theorem flagWrite_hW (b : Bool) (d : BitVec 5) (v : BitVec 64) (f : BitVec 4) (r : Regs) :
    (Forms.AddSubShift.writeX64 d v (if b then Forms.AddSubImm.setNZCV f r else r))._PC = r._PC ∧
      Register.__BranchTaken.get
          (Forms.AddSubShift.writeX64 d v (if b then Forms.AddSubImm.setNZCV f r else r)) =
        Register.__BranchTaken.get r ∧
      (Forms.AddSubShift.writeX64 d v (if b then Forms.AddSubImm.setNZCV f r else r)).PSTATE.EL =
        r.PSTATE.EL := by
  obtain ⟨h1, h2, h3⟩ := SvebM1b.writeX64_hW d v (if b then Forms.AddSubImm.setNZCV f r else r)
  rw [h1, h2, h3]
  cases b <;> exact ⟨rfl, rfl, rfl⟩

/-- A `writeX64` after an optional flag write: the GPR write. -/
theorem flagWrite_gpr (b : Bool) (d : BitVec 5) (v : BitVec 64) (f : BitVec 4) (r : Regs) :
    (Forms.AddSubShift.writeX64 d v (if b then Forms.AddSubImm.setNZCV f r else r)).gpr =
      r.gpr.setIfInBounds d.toNat v := by
  rw [writeX64_gprA]; cases b <;> rfl

/-- A `writeX64` after the flag write `f`: the flags are `f`'s bits. -/
theorem flagWrite_set (d : BitVec 5) (v : BitVec 64) (f : BitVec 4) (r : Regs) :
    (Forms.AddSubShift.writeX64 d v (Forms.AddSubImm.setNZCV f r)).PSTATE.N =
        Sail.BitVec.extractLsb f 3 3 ∧
      (Forms.AddSubShift.writeX64 d v (Forms.AddSubImm.setNZCV f r)).PSTATE.Z =
        Sail.BitVec.extractLsb f 2 2 ∧
      (Forms.AddSubShift.writeX64 d v (Forms.AddSubImm.setNZCV f r)).PSTATE.C =
        Sail.BitVec.extractLsb f 1 1 ∧
      (Forms.AddSubShift.writeX64 d v (Forms.AddSubImm.setNZCV f r)).PSTATE.V =
        Sail.BitVec.extractLsb f 0 0 := by
  rw [(writeX64_kept _ _ _).1]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- A `writeX64` after an optional flag write keeps SP, the vector file, FPCR/FPSR and TLS. -/
theorem flagWrite_kept (b : Bool) (d : BitVec 5) (v : BitVec 64) (f : BitVec 4) (r : Regs) :
    let r' := Forms.AddSubShift.writeX64 d v (if b then Forms.AddSubImm.setNZCV f r else r)
    r'.SP_EL0 = r.SP_EL0 ∧ r'._Z = r._Z ∧ r'.FPCR = r.FPCR ∧ r'.FPSR = r.FPSR ∧
      r'.bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      r'.bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0 := by
  obtain ⟨-, k1, k2, k3, k4, k5, k6⟩ :=
    writeX64_kept d v (if b then Forms.AddSubImm.setNZCV f r else r)
  intro r'
  show _ ∧ _
  rw [k1, k2, k3, k4, k5, k6]
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shifted ADD/SUB: the GPR write (from the GPRs). -/
theorem addSub_hWgA (S op : Bool) (x : Forms.AddSubShift.Fields) (r : Regs) :
    (Forms.AddSubShift.writeResult S op x r).gpr =
      r.gpr.setIfInBounds x.Rd.toNat (Forms.AddSubShift.result S op x (onGpr r.gpr)).1 :=
  flagWrite_gpr _ _ _ _ _

/-- Shifted ADD/SUB without `S` keeps the flags (`hWf` with `G = userNZCV`). -/
theorem addSub_hWf_keep (op : Bool) (x : Forms.AddSubShift.Fields) (m : IsaWitness.Std.State)
    (h : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubShift.writeResult false op x m.regs).PSTATE.N =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 3 3 ∧
      (Forms.AddSubShift.writeResult false op x m.regs).PSTATE.Z =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 2 2 ∧
      (Forms.AddSubShift.writeResult false op x m.regs).PSTATE.C =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 1 1 ∧
      (Forms.AddSubShift.writeResult false op x m.regs).PSTATE.V =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 0 0 :=
  hWf_keep (Forms.AddSubShift.writeResult false op x) (fun r => (writeX64_kept _ _ r).1) m h

/-- Shifted ADDS/SUBS/CMP/CMN: the flags (from the GPRs, through the user view). -/
theorem addSub_hWf (op : Bool) (x : Forms.AddSubShift.Fields) (m : IsaWitness.Std.State)
    (_ : m.regs.PSTATE.EL = 0#2) :
    (Forms.AddSubShift.writeResult true op x m.regs).PSTATE.N = Sail.BitVec.extractLsb
        (Forms.AddSubShift.result true op x (onGpr (gprVec (projRegs m)))).2 3 3 ∧
      (Forms.AddSubShift.writeResult true op x m.regs).PSTATE.Z = Sail.BitVec.extractLsb
        (Forms.AddSubShift.result true op x (onGpr (gprVec (projRegs m)))).2 2 2 ∧
      (Forms.AddSubShift.writeResult true op x m.regs).PSTATE.C = Sail.BitVec.extractLsb
        (Forms.AddSubShift.result true op x (onGpr (gprVec (projRegs m)))).2 1 1 ∧
      (Forms.AddSubShift.writeResult true op x m.regs).PSTATE.V = Sail.BitVec.extractLsb
        (Forms.AddSubShift.result true op x (onGpr (gprVec (projRegs m)))).2 0 0 := by
  rw [gprVec_projRegs, ← addSub_onGpr]
  exact flagWrite_set _ _ _ _

/-- Logical (shifted register): the GPR write (from the GPRs). -/
theorem logical_hWgA (op : LogicalOp) (inv flags : Bool) (x : Forms.LogicalShift.Operands)
    (r : Regs) :
    (Forms.LogicalShift.writeResult op inv flags x r).gpr =
      r.gpr.setIfInBounds x.Rd.toNat (Forms.LogicalShift.result op inv x (onGpr r.gpr)).1 :=
  flagWrite_gpr _ _ _ _ _

/-- Logical (shifted register) without flags (`AND`/`ORR`/`ORN`/`BIC`/`EOR`/`EON`) keeps the
flags (`hWf` with `G = userNZCV`). -/
theorem logical_hWf_keep (op : LogicalOp) (inv : Bool) (x : Forms.LogicalShift.Operands)
    (m : IsaWitness.Std.State) (h : m.regs.PSTATE.EL = 0#2) :
    (Forms.LogicalShift.writeResult op inv false x m.regs).PSTATE.N =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 3 3 ∧
      (Forms.LogicalShift.writeResult op inv false x m.regs).PSTATE.Z =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 2 2 ∧
      (Forms.LogicalShift.writeResult op inv false x m.regs).PSTATE.C =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 1 1 ∧
      (Forms.LogicalShift.writeResult op inv false x m.regs).PSTATE.V =
        Sail.BitVec.extractLsb (userNZCV (projRegs m)) 0 0 :=
  hWf_keep (Forms.LogicalShift.writeResult op inv false x) (fun r => (writeX64_kept _ _ r).1) m h

/-- `ANDS`/`BICS`/`TST`: the flags (from the GPRs, through the user view). -/
theorem logical_hWf (op : LogicalOp) (inv : Bool) (x : Forms.LogicalShift.Operands)
    (m : IsaWitness.Std.State) (_ : m.regs.PSTATE.EL = 0#2) :
    (Forms.LogicalShift.writeResult op inv true x m.regs).PSTATE.N = Sail.BitVec.extractLsb
        (Forms.LogicalShift.result op inv x (onGpr (gprVec (projRegs m)))).2 3 3 ∧
      (Forms.LogicalShift.writeResult op inv true x m.regs).PSTATE.Z = Sail.BitVec.extractLsb
        (Forms.LogicalShift.result op inv x (onGpr (gprVec (projRegs m)))).2 2 2 ∧
      (Forms.LogicalShift.writeResult op inv true x m.regs).PSTATE.C = Sail.BitVec.extractLsb
        (Forms.LogicalShift.result op inv x (onGpr (gprVec (projRegs m)))).2 1 1 ∧
      (Forms.LogicalShift.writeResult op inv true x m.regs).PSTATE.V = Sail.BitVec.extractLsb
        (Forms.LogicalShift.result op inv x (onGpr (gprVec (projRegs m)))).2 0 0 := by
  rw [gprVec_projRegs, ← logical_onGpr]
  exact flagWrite_set _ _ _ _

end CertiFFI.Card.Rules.Release.Export.KitL1
