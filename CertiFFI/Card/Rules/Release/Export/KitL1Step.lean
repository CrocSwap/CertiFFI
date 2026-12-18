/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebCycleFrame
import IsaWitness.Release.Export.UserSveReached
/-!
# IsaWitness.Release.Export.KitL1Step

Card kit lane L1 (Doug D1999), pieces P2/P3: register-form cycles whose write reads the EL0 user
view (`projRegs`: PC, SP, GPRs, flags), not only the GPR file.

* `regForm_core`: a register-form cycle at EL0 from `s` to `t`: the executing state `sExec`
  (reached from `s`, same user view, at EL0), `t`'s PC is `s`'s plus 4, `t` has `sExec`'s memory,
  and every location outside `InstrFrame.endFp` agrees between the write `Wr` at `sExec` (after
  the decode's `SEE` set) and `t`.
* `regForm_user` (P2): `regForm_gprR` for a write whose value `F` reads the user view at the
  executing state: `t.regs.gpr = s.regs.gpr.setIfInBounds d (F (projRegs s))` (ADR/ADRP read the
  PC of the instruction itself; `MOV x, SP`/`ADD x, SP, #imm` read SP; conditional select reads
  the flags).
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- `SEE.set` does not touch the user view. -/
theorem projRegs_see (see : Int) (m : State) :
    projRegs { m with regs := Register.SEE.set see m.regs } = projRegs m := rfl

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **The register-form cycle core.** -/
theorem regForm_core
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
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ sExec.regs.PSTATE.EL = 0#2 ∧
      t.regs._PC = s.regs._PC + 4#64 ∧ t.mem = sExec.mem ∧
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] (Wr (Register.SEE.set see sExec.regs)) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, sMid, hreach, hp, hm, hmm, he, ha⟩ :=
    regForm_instr I hI hCL hS4 hP hClean hDraws H hcyc
    w hfw f D hdata hcf see ks sites Wr fp x hx hprog hbti InstrFrame.endFp hend
  obtain ⟨hWpc, hWbt, hWel⟩ := hW (Register.SEE.set see sExec.regs)
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, hreach, hp, hEL, ?_, he.memPreserved.trans hmm, fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get (Register.SEE.set see sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl

/-- **P2: a register-form cycle whose value reads the user view.** -/
theorem regForm_user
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
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hW : ∀ r : Regs, (Wr r)._PC = r._PC ∧
      Register.__BranchTaken.get (Wr r) = Register.__BranchTaken.get r ∧
      (Wr r).PSTATE.EL = r.PSTATE.EL)
    (d : Nat) (F : UserRegs → BitVec 64)
    (hWg : ∀ m : State, m.regs.PSTATE.EL = 0#2 →
      (Wr m.regs).gpr = m.regs.gpr.setIfInBounds d (F (projRegs m)))
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds d (F (projRegs s)) := by
  obtain ⟨sExec, hreach, hp, hEL, hpc, hm, ha⟩ := regForm_core I hI hCL hS4 hP hClean hDraws H
    hcyc hs0 w hfw f D hdata hcf see ks sites Wr fp x hx hprog hbti hW hend
  refine ⟨sExec, hreach, hp, hpc, hm, ?_⟩
  have hg := hWg { sExec with regs := Register.SEE.set see sExec.regs } hEL
  rw [projRegs_see, hp] at hg
  rw [gpr_of_endAgree ha]
  exact hg.trans (by rw [see_gpr, gpr_of_projRegs hp])

/-! ## P3: flags and the kept user registers -/

/-- Agreement outside `endFp` at one location `l` that avoids it. -/
private theorem endAgree_at {A B : Regs}
    (h : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] A B)
    (l : Loc) (hl : ∀ y ∈ InstrFrame.endFp, y.overlaps l = false) : l.copy A B = B :=
  h l hl l (List.mem_singleton.mpr rfl)

/-- Agreement outside `endFp` fixes the flags. -/
theorem nzcv_of_endAgree {A B : Regs}
    (h : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] A B) :
    B.PSTATE.N = A.PSTATE.N ∧ B.PSTATE.Z = A.PSTATE.Z ∧ B.PSTATE.C = A.PSTATE.C ∧
      B.PSTATE.V = A.PSTATE.V := by
  have e := endAgree_at h .nzcv (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := congrArg (fun q : Regs => q.PSTATE.N) e; simpa [Loc.copy] using this.symm
  · have := congrArg (fun q : Regs => q.PSTATE.Z) e; simpa [Loc.copy] using this.symm
  · have := congrArg (fun q : Regs => q.PSTATE.C) e; simpa [Loc.copy] using this.symm
  · have := congrArg (fun q : Regs => q.PSTATE.V) e; simpa [Loc.copy] using this.symm

/-- Agreement outside `endFp` fixes `SP_EL0`, the vector file, `FPCR`, `FPSR` and the two
user TLS registers. -/
theorem kept_of_endAgree {A B : Regs}
    (h : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] A B) :
    B.SP_EL0 = A.SP_EL0 ∧ B._Z = A._Z ∧ B.FPCR = A.FPCR ∧ B.FPSR = A.FPSR ∧
      B.bank_BitVec_64 .TPIDR_EL0 = A.bank_BitVec_64 .TPIDR_EL0 ∧
      B.bank_BitVec_64 .TPIDRRO_EL0 = A.bank_BitVec_64 .TPIDRRO_EL0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Regs.SP_EL0 (endAgree_at h (.field .SP_EL0) (by decide))
    simpa [Loc.copy] using this.symm
  · apply Vector.ext
    intro i hi
    have := congrArg (fun q : Regs => q._Z[i])
      (endAgree_at h (.z ⟨i, hi⟩) (by revert i; decide))
    simpa [Loc.copy] using this.symm
  · have := congrArg Regs.FPCR (endAgree_at h (.field .FPCR) (by decide))
    simpa [Loc.copy] using this.symm
  · have := congrArg Regs.FPSR (endAgree_at h (.field .FPSR) (by decide))
    simpa [Loc.copy] using this.symm
  · have := congrArg (fun q : Regs => q.bank_BitVec_64 .TPIDR_EL0)
      (endAgree_at h (.bBitVec_64 .TPIDR_EL0) (by decide))
    simpa [Loc.copy] using this.symm
  · have := congrArg (fun q : Regs => q.bank_BitVec_64 .TPIDRRO_EL0)
      (endAgree_at h (.bBitVec_64 .TPIDRRO_EL0) (by decide))
    simpa [Loc.copy] using this.symm

/-- **P3: a register-form cycle that sets the flags from the user view** (`SUBS`/`ADDS`/`ANDS`,
`CMP`/`CMN`/`TST` with `d = 31`), with the frame twin: a write that keeps `SP_EL0`, the vector
file, `FPCR`, `FPSR` and the TLS registers keeps them at `t` (the low 128 bits of each `Z` are the
user view's `vlow`). The flags are `G`'s bits as `setNZCV` writes them. -/
theorem regForm_nzcv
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
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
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
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      t.mem = sExec.mem ∧ t.regs.gpr = s.regs.gpr.setIfInBounds d (F (projRegs s)) ∧
      (t.regs.PSTATE.N = Sail.BitVec.extractLsb (G (projRegs s)) 3 3 ∧
        t.regs.PSTATE.Z = Sail.BitVec.extractLsb (G (projRegs s)) 2 2 ∧
        t.regs.PSTATE.C = Sail.BitVec.extractLsb (G (projRegs s)) 1 1 ∧
        t.regs.PSTATE.V = Sail.BitVec.extractLsb (G (projRegs s)) 0 0) ∧
      t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      t.regs.FPCR = s.regs.FPCR ∧ t.regs.FPSR = s.regs.FPSR ∧
      t.regs.bank_BitVec_64 .TPIDR_EL0 = s.regs.bank_BitVec_64 .TPIDR_EL0 ∧
      t.regs.bank_BitVec_64 .TPIDRRO_EL0 = s.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
  obtain ⟨sExec, hreach, hp, hEL, hpc, hm, ha⟩ := regForm_core I hI hCL hS4 hP hClean hDraws H
    hcyc hs0 w hfw f D hdata hcf see ks sites Wr fp x hx hprog hbti hW hend
  have hEL' : (Register.SEE.set see sExec.regs).PSTATE.EL = 0#2 := hEL
  have hg := hWg { sExec with regs := Register.SEE.set see sExec.regs } hEL'
  have hf := hWf { sExec with regs := Register.SEE.set see sExec.regs } hEL'
  rw [projRegs_see, hp] at hg hf
  obtain ⟨kN, kZ, kC, kV⟩ := nzcv_of_endAgree ha
  obtain ⟨kS, kZr, kF, kFs, kT, kTr⟩ := kept_of_endAgree ha
  obtain ⟨wS, wZ, wF, wFs, wT, wTr⟩ := hK (Register.SEE.set see sExec.regs)
  have uS := congrArg UserRegs.sp hp
  have uV := congrArg UserRegs.vlow hp
  have uF := congrArg UserRegs.fpControl hp
  have uFs := congrArg UserRegs.fpStatus hp
  have uT := congrArg UserRegs.tlsRW hp
  have uTr := congrArg UserRegs.tlsRO hp
  simp only [projRegs] at uS uV uF uFs uT uTr
  refine ⟨sExec, hreach, hp, hpc, hm, ?_, ⟨kN.trans hf.1, kZ.trans hf.2.1, kC.trans hf.2.2.1,
    kV.trans hf.2.2.2⟩, kS.trans (wS.trans uS), fun i => ?_, kF.trans (wF.trans uF),
    kFs.trans (wFs.trans uFs), kT.trans (wT.trans uT), kTr.trans (wTr.trans uTr)⟩
  · rw [gpr_of_endAgree ha]
    exact hg.trans (by rw [see_gpr, gpr_of_projRegs hp])
  · rw [kZr, wZ]
    exact congrFun uV i

end CertiFFI.Card.Rules.Release.Export.KitL1
