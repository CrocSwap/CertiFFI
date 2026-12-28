/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RegDefs
public import IsaWitness.Release.Export.SvebUserFrameV1
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs
public import IsaWitness.Release.Export.SvebCycleFrame
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import IsaWitness.Release.Export.KitL1Step
public import CertiFFI.Card.Rules.Release.Export.KitL1Val
/-!
# `Release.TwoRun.CalleeSummary.Step.Reg`: register-form words of any trace (D2309 C1)

`regStep`: one user cycle from `LineCert.Ready k` at a register-form index (the form's shape data
as `SvebCycleFrame.regForm_gprR` takes it, and `LineCert.siteReg`): PC + 4, the GPR write, and the
executing state's reach with the end state's memory (`Step.bytes_of_reach`'s input).
-/
open IsaWitness.Release.Export.SvebM1b (RegShape kit_hend_of regForm_gprR)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- With the user view's own flags (`userNZCV`) at EL0, the flags are kept. -/
theorem RegOut.flags_keep {w : BitVec 32} {s t : State} {d : Nat} {v : BitVec 64}
    (h : RegOut w s t d v (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s))) (hel : s.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨-, -, ⟨hN, hZ, hC, hV⟩, -⟩ := h
  obtain ⟨b3, b2, b1, b0⟩ := IsaWitness.Release.Export.KitL1.userNZCV_bits (projRegs s)
  obtain ⟨u3, u2, u1, u0⟩ := IsaWitness.Release.Export.KitL1.projRegs_nzcv s hel
  exact ⟨hN.trans (b3.trans u3), hZ.trans (b2.trans u2), hC.trans (b1.trans u1),
    hV.trans (b0.trans u0)⟩

section Reg
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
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
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **The register-form step** at index `k`. -/
theorem regStep (k : Nat) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = words k)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (d : Nat) (F : Vector (BitVec 64) 31 → BitVec 64)
    (hWg : ∀ r : Regs, (Wr r).gpr = r.gpr.setIfInBounds d (F r.gpr))
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds d (F s.regs.gpr) ∧
      ∃ sExec, (∃ sF drawn, ReachExec (seeReset s) sF sExec drawn (words k)) ∧
        t.mem = sExec.mem := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, hreach, -, hpc, hm, hg⟩ :=
    regForm_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf f D hdata hcf see ks sites Wr fp
      x hx hprog (fun s0 h s' hs' => hsl _ hsite see s0 h s' hs') hW d F hWg hend
  exact ⟨hpc, hg, sExec, hreach, hm⟩

/-- **The register-form step with flags** at index `k` (`KitL1.regForm_nzcv`): the write and the
flags read the user view; `SP_EL0`, `TPIDR_EL0`, `TPIDRRO_EL0` are kept. -/
theorem nzcvStep (k : Nat) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = words k)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (d : Nat) (F : UserRegs → BitVec 64)
    (hWg : ∀ m : State, m.regs.PSTATE.EL = 0#2 →
      (Wr m.regs).gpr = m.regs.gpr.setIfInBounds d (F (projRegs m)))
    (G : UserRegs → BitVec 4)
    (hWf : ∀ m : State, m.regs.PSTATE.EL = 0#2 →
      (Wr m.regs).PSTATE.N = Sail.BitVec.extractLsb (G (projRegs m)) 3 3 ∧
      (Wr m.regs).PSTATE.Z = Sail.BitVec.extractLsb (G (projRegs m)) 2 2 ∧
      (Wr m.regs).PSTATE.C = Sail.BitVec.extractLsb (G (projRegs m)) 1 1 ∧
      (Wr m.regs).PSTATE.V = Sail.BitVec.extractLsb (G (projRegs m)) 0 0)
    (hK : ∀ r : Regs, (Wr r).SP_EL0 = r.SP_EL0 ∧ (Wr r)._Z = r._Z ∧ (Wr r).FPCR = r.FPCR ∧
      (Wr r).FPSR = r.FPSR ∧ (Wr r).bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Wr r).bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0)
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = s.regs.gpr.setIfInBounds d (F (projRegs s)) ∧
      (t.regs.PSTATE.N = Sail.BitVec.extractLsb (G (projRegs s)) 3 3 ∧
        t.regs.PSTATE.Z = Sail.BitVec.extractLsb (G (projRegs s)) 2 2 ∧
        t.regs.PSTATE.C = Sail.BitVec.extractLsb (G (projRegs s)) 1 1 ∧
        t.regs.PSTATE.V = Sail.BitVec.extractLsb (G (projRegs s)) 0 0) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 ∧
      ∃ sExec, (∃ sF drawn, ReachExec (seeReset s) sF sExec drawn (words k)) ∧
        t.mem = sExec.mem := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨sExec, hreach, -, hpc, hm, hg, hnz, hsp, -, -, -, ht, htr⟩ :=
    IsaWitness.Release.Export.KitL1.regForm_nzcv I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf f D hdata hcf see ks sites
      Wr fp x hx hprog (fun s0 h s' hs' => hsl _ hsite see s0 h s' hs') hW d F hWg G hWf hK hend
  exact ⟨hpc, hg, hnz, hsp, ht, htr, sExec, hreach, hm⟩

/-- **The register-form step's user frame** at index `k`: the low vector halves and `ExtraKept`
(FPCR, DIT, SSBS, TLS) are kept (`KitL1.regForm_nzcv`, `SvebM1b.regForm_extraR`). -/
theorem regKeep (k : Nat) (f : Form) (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = words k)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (d : Nat) (F : UserRegs → BitVec 64)
    (hWg : ∀ m : State, m.regs.PSTATE.EL = 0#2 →
      (Wr m.regs).gpr = m.regs.gpr.setIfInBounds d (F (projRegs m)))
    (G : UserRegs → BitVec 4)
    (hWf : ∀ m : State, m.regs.PSTATE.EL = 0#2 →
      (Wr m.regs).PSTATE.N = Sail.BitVec.extractLsb (G (projRegs m)) 3 3 ∧
      (Wr m.regs).PSTATE.Z = Sail.BitVec.extractLsb (G (projRegs m)) 2 2 ∧
      (Wr m.regs).PSTATE.C = Sail.BitVec.extractLsb (G (projRegs m)) 1 1 ∧
      (Wr m.regs).PSTATE.V = Sail.BitVec.extractLsb (G (projRegs m)) 0 0)
    (hK : ∀ r : Regs, (Wr r).SP_EL0 = r.SP_EL0 ∧ (Wr r)._Z = r._Z ∧ (Wr r).FPCR = r.FPCR ∧
      (Wr r).FPSR = r.FPSR ∧ (Wr r).bank_BitVec_64 .TPIDR_EL0 = r.bank_BitVec_64 .TPIDR_EL0 ∧
      (Wr r).bank_BitVec_64 .TPIDRRO_EL0 = r.bank_BitVec_64 .TPIDRRO_EL0)
    (hWx : ∀ r : Regs, IsaWitness.Release.Export.SvebM1b.ExtraKept r (Wr r))
    (hsl : ∀ u, Site k u → siteReg (words k) u) (s t : State)
    (hR : StepReady I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      IsaWitness.Release.Export.SvebM1b.ExtraKept s.regs t.regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨-, -, -, -, -, -, -, -, hz, -⟩ :=
    IsaWitness.Release.Export.KitL1.regForm_nzcv I hI hCL hS4 hP hClean hDraws H hcyc hel _ hf f D hdata hcf see ks sites
      Wr fp x hx hprog (fun s0 h s' hs' => hsl _ hsite see s0 h s' hs') hW d F hWg G hWf hK hend
  have hx := IsaWitness.Release.Export.SvebM1b.regForm_extraR I hI hCL hS4 hP hClean hDraws H hcyc _ hf f D hdata hcf see
    ks sites Wr fp x hx hprog (fun s0 h s' hs' => hsl _ hsite see s0 h s' hs') hWx hend
  exact ⟨fun i => by rw [hz i]; rfl, hx⟩

end Reg
end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
