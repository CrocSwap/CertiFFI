/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitL1Frame
import IsaWitness.Release.Export.UserSveReached
/-!
# IsaWitness.Release.Export.KitL1Sp

Card kit lane L1 (Doug D1999): the SP-writing twin of `regForm_user` (reviewer-2 note (b)).
ADD/SUB (immediate) with `Rd = 31` and no `S` writes `SP_EL0` (`add sp, sp, #n`; `mov sp, xN`).

* `regForm_sp`: a `RegShape` form whose write `Wr` sets `SP_EL0` to a user-view value `G` and keeps
  the GPRs, `PSTATE`, the vector file, `FPSR` and `ExtraKept`: `t`'s `SP_EL0` is `G (projRegs s)`;
  GPRs, flags, vlow, `FPSR` and `ExtraKept` (FPCR, DIT, SSBS, TLS) are `s`'s.
* `addSubImm_hWs`, `addSubImm_hWk` (`Rd = 31`, no `S`): ADD/SUB (immediate)'s write meets them
  with `G = (addSubImmU op x ·).1`.
-/
open IsaWitness.Release.Export.SvebM1b (reach_regs)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitL1
open IsaWitness.ModelIface.Model IsaWitness.Forms.Impl IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.SvebM1b
set_option autoImplicit false

/-- ADD/SUB (immediate) to `SP` (`Rd = 31`, no `S`) writes `SP_EL0` with the result. -/
theorem addSubImm_hWs (op : Bool) (x : Forms.AddSubImm.Fields) (h : ¬ x.Rd.toNat < 31)
    (m : IsaWitness.Std.State) :
    (Forms.AddSubImm.writeResult false op x m.regs).SP_EL0 = (addSubImmU op x (projRegs m)).1 := by
  unfold Forms.AddSubImm.writeResult Forms.AddSubImm.writeDst
  simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  rw [addSubImm_result]

/-- ADD/SUB (immediate) to `SP` keeps the GPRs, `PSTATE`, the vector file, `FPSR` and
`ExtraKept`. -/
theorem addSubImm_hWk (op : Bool) (x : Forms.AddSubImm.Fields) (h : ¬ x.Rd.toNat < 31)
    (r : Regs) :
    (Forms.AddSubImm.writeResult false op x r).gpr = r.gpr ∧
      (Forms.AddSubImm.writeResult false op x r).PSTATE = r.PSTATE ∧
      (Forms.AddSubImm.writeResult false op x r)._Z = r._Z ∧
      (Forms.AddSubImm.writeResult false op x r).FPSR = r.FPSR ∧
      ExtraKept r (Forms.AddSubImm.writeResult false op x r) := by
  refine ⟨?_, ?_, ?_, ?_, addSubImm_hWx _ _ _ _⟩ <;>
    (unfold Forms.AddSubImm.writeResult Forms.AddSubImm.writeDst
     simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte])

open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **An SP-writing register form's cycle** (`regForm_core`'s premises): `t`'s `SP_EL0` is
`G (projRegs s)`; its GPRs, flags, vector file (low 128 bits), `FPSR` and `ExtraKept` registers are
`s`'s. -/
theorem regForm_sp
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
    (G : UserRegs → BitVec 64)
    (hWs : ∀ m : State, m.regs.PSTATE.EL = 0#2 → (Wr m.regs).SP_EL0 = G (projRegs m))
    (hWk : ∀ r : Regs, (Wr r).gpr = r.gpr ∧ (Wr r).PSTATE = r.PSTATE ∧ (Wr r)._Z = r._Z ∧
      (Wr r).FPSR = r.FPSR ∧ ExtraKept r (Wr r))
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ sExec : State, (∃ sF drawn, ReachExec s sF sExec drawn w) ∧
      projRegs sExec = projRegs s ∧ t.regs._PC = s.regs._PC + 4#64 ∧ t.mem = sExec.mem ∧
      t.regs.SP_EL0 = G (projRegs s) ∧ t.regs.gpr = s.regs.gpr ∧
      (t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
        t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) ∧
      (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      t.regs.FPSR = s.regs.FPSR ∧ ExtraKept s.regs t.regs := by
  obtain ⟨sExec, hreach, hp, hEL, hpc, hm, ha⟩ := regForm_core I hI hCL hS4 hP hClean hDraws H
    hcyc hs0 w hfw f D hdata hcf see ks sites Wr fp x hx hprog hbti hW hend
  obtain ⟨_, _, hre⟩ := hreach
  obtain ⟨bg, bP, bZ, bFs, bX⟩ := hWk (Register.SEE.set see sExec.regs)
  obtain ⟨kN, kZ, kC, kV⟩ := nzcv_of_endAgree ha
  obtain ⟨kS, kZr, -, kFs, -, -⟩ := kept_of_endAgree ha
  obtain ⟨xn, xz, xc, xv⟩ := projRegs_nzcv sExec hEL
  obtain ⟨sn, sz, sc, sv⟩ := projRegs_nzcv s hs0
  have un := congrArg UserRegs.n hp
  have uz := congrArg UserRegs.z hp
  have uc := congrArg UserRegs.c hp
  have uv := congrArg UserRegs.v hp
  have uV := congrArg UserRegs.vlow hp
  have uFs := congrArg UserRegs.fpStatus hp
  simp only [projRegs] at uV uFs
  have hPN : (Register.SEE.set see sExec.regs).PSTATE = sExec.regs.PSTATE := rfl
  have hs := hWs { sExec with regs := Register.SEE.set see sExec.regs } hEL
  rw [projRegs_see, hp] at hs
  refine ⟨sExec, ⟨_, _, hre⟩, hp, hpc, hm, kS.trans hs, ?_, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_,
    kFs.trans (bFs.trans uFs), ?_⟩
  · rw [gpr_of_endAgree ha, bg, see_gpr, gpr_of_projRegs hp]
  · rw [kN, bP, hPN, ← xn, un, sn]
  · rw [kZ, bP, hPN, ← xz, uz, sz]
  · rw [kC, bP, hPN, ← xc, uc, sc]
  · rw [kV, bP, hPN, ← xv, uv, sv]
  · rw [kZr, bZ]
    exact congrFun uV i
  · exact extraKept_trans (extraKept_of_prefix hp (reach_regs hS4 H hre).2.2)
      (extraKept_trans (extraKept_see see _) (extraKept_trans bX (extraKept_of_endAgree ha)))

end CertiFFI.Card.Rules.Release.Export.KitL1
