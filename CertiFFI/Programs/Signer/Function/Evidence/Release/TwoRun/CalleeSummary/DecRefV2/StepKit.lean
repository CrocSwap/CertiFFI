/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.TraceNext
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StaticAvoid
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM0
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM4
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.LoadR
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.StpOffF
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.LdpOffF
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.RetF
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameHop
public import CertiFFI.Card.Rules.Release.Export.KitBranchStep
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame

/-!
# `DecRefV2.StepKit`: generic single-step invariant combinators for all 13 instruction classes (D2617 K2)

Provides reusable `Inv e s0 k s → Inv e s0 (k + 1) t` combinators for:
- `hM_reg` (ALU), `hM_bcond` (taken/not-taken), `hM_cbz` (taken/not-taken), `hM_bl` (`bl mi_free`),
- `hM_ld` (unsigned-offset load), `hM_ldR` (register-offset load), `hM_st` (unsigned-offset store),
- `hM_stpPre` (prologue pre-index `stp`), `hM_stpOff` (prologue offset `stp`),
- `hM_ldp` (epilogue offset `ldp`), `hM_ldpPost` (epilogue post-index `ldp`),
- `hM_ret` (internal `mi_free` return & external `lean_dec_ref_cold` return),
- `hM_mrs` (`mrs x9, tpidr_el0` via `Step.mrsTpidr_gpr` + `Step.mrsTpidr_frame` + `Step.hops_of_frame`).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Translate IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open Push (invF)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## `FgtTpidrOff` Carry from `Agree rebuildLocs` -/

/-- `FgtTpidrOff` is preserved whenever `rebuildLocs` agree (`FeatureImpl`, `SCR_EL3`, `HCR_EL2`). -/
theorem fgt_of_agree {r r' : ArmFull.Regs} (hA : Agree rebuildLocs r r')
    (hf : Step.FgtTpidrOff r) : Step.FgtTpidrOff r' := by
  have hF : r.FeatureImpl = r'.FeatureImpl := by
    have h := hA (.field .FeatureImpl) (by decide)
    simpa [Loc.copy] using congrArg ArmFull.Regs.FeatureImpl h
  have hS : r.bank_BitVec_64 .SCR_EL3 = r'.bank_BitVec_64 .SCR_EL3 := by
    have h := hA (.bBitVec_64 .SCR_EL3) (by decide)
    simpa [Loc.copy] using congrArg (fun x => x.bank_BitVec_64 .SCR_EL3) h
  have hH : ArmFull.Register.HCR_EL2.get r = ArmFull.Register.HCR_EL2.get r' := by
    have h := hA (.bBitVec_64 .HCR_EL2) (by decide)
    simpa [Loc.copy, ArmFull.Register.HCR_EL2, ArmFull.Regs.ref_BitVec_64] using
      congrArg (fun x => x.bank_BitVec_64 .HCR_EL2) h
  exact Step.fgt_congr hF hS hH hf

/-- An untagged byte in `KitMem.InFoot va n` for a store span `(va, n) ∈ e.stores` has
`(q - va).toNat < n` (since `va + n ≤ 2 ^ 56` by `Ent.stores_bound`). -/
private theorem inFoot_lt_of_store {e : Ent} (hok : e.Ok) {va q : BitVec 64} {n : Nat}
    (hmem : (va, n) ∈ e.stores) (hq : KitMem.Untagged q) (hf : KitMem.InFoot va n q) :
    (q - va).toNat < n := by
  have hb := e.stores_bound hok (va, n) hmem
  rcases hf with ⟨j, hj, hteq⟩
  have huntag : ∀ x : BitVec 64, x.toNat < 2 ^ 56 → x &&& 0x00ffffffffffffff#64 = x := by
    intro x hx
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  have heq : q = va + BitVec.ofNat 64 j := by
    unfold KitMem.Untagged at hq
    unfold KitMem.TagEq KitMem.untag at hteq
    have hlt : (va + BitVec.ofNat 64 j).toNat < 2 ^ 56 := by bv_omega
    rw [huntag _ hlt] at hteq
    rw [huntag q (by omega)] at hteq
    exact hteq
  have hsub : q - va = BitVec.ofNat 64 j := by rw [heq]; bv_omega
  rw [hsub, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj

section StepKit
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
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-! ## 1. ALU Register Step (`hM_reg`) -/

theorem hM_reg (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t) {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (hout : Step.RegOut (words k) s t d v fl)
    (hk : (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs)
    (hg : s.regs.gpr.setIfInBounds d v = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hconds : Conds (k + 1) t) :
    Inv e s0 (k + 1) t := by
  obtain ⟨-, hgt, -, hspt, -, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ := hout
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  refine Inv.next hok hInv B hav' hcyc (hgt.trans hg) (by rw [hspt, hInv.sp, hsp]) hk.1 hk.2 hfgt
    (fun q hq => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview])
    (fun q _ _ => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    hconds

/-! ## 2. Conditional Branch Step (`hM_bcond`, taken or not-taken) -/

theorem hM_bcond (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : Forms.Branch.BCond.Fields)
    (hcf : classifyForm (words k) = some Forms.Branch.BCond.form)
    (hx : Forms.Branch.BCond.encode x = words k)
    (hsb : ∀ u, Site k u → Step.siteBcond (words k) u)
    (hlow : (Forms.Branch.Cond.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = (if Forms.Conditional.holds x.cond s.regs.PSTATE then
      Forms.Branch.Cond.target x.imm19 s.regs else s.regs._PC + 4#64) ∧
      Inv e s0 (k + 1) t := by
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.bcondStepF I hI invF words Site hCL hS4 hP hClean hDraws k x s t hcf hx hsb hlow hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc
    (hgt.trans (hInv.gpr.trans hg.symm))
    (hkV.1.1.trans (hInv.sp.trans hsp.symm))
    hkV.1.2.2.2.2.2.2 hkV.2 hfgt
    (fun q hq => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview])
    (fun q _ _ => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    hconds⟩

/-! ## 3. `CBZ` Branch Step (`hM_cbz`, taken or not-taken) -/

theorem hM_cbz (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : Forms.Branch.CBZ.Fields)
    (hcf : classifyForm (words k) = some Forms.Branch.CBZ.form)
    (hx : Forms.Branch.CBZ.encode x = words k)
    (hsb : ∀ u, Site k u → Step.siteCbz (words k) u)
    (hlow : (Forms.Branch.Compare.target x.imm19 s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = (if ArmFull.Functions.IsZero (Forms.Branch.Compare.operand x.sf x.Rt.toNat s.regs)
      then Forms.Branch.Compare.target x.imm19 s.regs else s.regs._PC + 4#64) ∧
      Inv e s0 (k + 1) t := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := id hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hgt, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.cbz_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf x hx
      (hsb _ hsite) hlow hend
  have hkV := KitBranch.cbz_userV1_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf x hx
    (hsb _ hsite) hend
  obtain ⟨c, acc', sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc
    (hgt.trans (hInv.gpr.trans hg.symm))
    (hkV.1.1.trans (hInv.sp.trans hsp.symm)) hkV.1.2.2.2.2.2.2 hkV.2 hfgt
    (fun q hq => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview])
    (fun q _ _ => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    hconds⟩

/-! ## 4. `BL` Step (`hM_bl`, step 17 `bl mi_free`) -/

theorem hM_bl (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (x : BitVec 26)
    (hcf : classifyForm (words k) = some Forms.Branch.BL.form)
    (hx : Forms.Branch.BL.encode x = words k)
    (hsb : ∀ u, Site k u → siteBl (words k) u)
    (hlow : (Forms.Branch.BL.target x s.regs).toNat < 2 ^ 55)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hg : s.regs.gpr.set 30 (s.regs._PC + 4#64) (by decide) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = Forms.Branch.BL.target x s.regs ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := id hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨hpc, hgt, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    KitBranch.bl_gpr_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf x hx
      (hsb _ hsite) hlow hend
  have hkV := KitBranch.bl_userV1_K I hI hCL hS4 hP hClean hDraws H hcyc hel (words k) hf hcf x hx
    (hsb _ hsite) hend
  obtain ⟨c, acc', sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (hgt.trans hg)
    (hkV.1.1.trans (hInv.sp.trans hsp.symm))
    hkV.1.2.2.2.2.2.2 hkV.2 hfgt
    (fun q hq => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview])
    (fun q _ _ => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    hconds⟩

/-! ## 5. Unsigned-Offset Load Step (`hM_ld`) -/

theorem hM_ld (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.loadUProg dsz regsz sg Rn Rt off)
    (hRt : Rt.toNat ≠ 31) (val : State → BitVec 64)
    (hsl : ∀ u, Site k u → siteLoadUB (words k) see dsz Rn off u)
    (hbind : ∀ u, Site k u → loadBindsB (words k) see dsz regsz sg Rn off (val u) u)
    (hg : (e.gAt k).setIfInBounds Rt.toNat (val (seeReset s)) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k) (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.loadStepRB I hI invF words Site hCL hS4 hP hClean hDraws k D
    hdata hcf E see ks hc x hx dsz regsz sg Rn Rt off hE hRt val hsl hbind s t hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 hfgt
    (fun q hq => by rw [hrd q hq.low, hInv.view q hq, hview])
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) hconds⟩

/-! ## 6. Register-Offset Load Step (`hM_ldR`) -/

theorem hM_ldR (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (Dp : Bool → D.Fields → Prog) (see : Int) (ks ks' : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.EodCases.cases Dp see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz regsz : Nat) (sg : Bool) (Rn Rt Rm : BitVec 5) (ext : ExtendType) (sh : Nat)
    (hD : ∀ b, Dp b x = IsaWitness.Forms.Impl.LdstKit.regDecode true b ks'
      (IsaWitness.Forms.Impl.LdstKit.regLoadProg dsz regsz sg Rn Rt Rm ext sh))
    (hRn : Rn.toNat ≠ 31) (hRt : Rt.toNat ≠ 31) (val : State → BitVec 64)
    (hsl : ∀ u, Site k u → Step.siteLoadR (words k) see dsz Rn Rm ext sh u)
    (hbind : ∀ u, Site k u → Step.loadBindsR (words k) see dsz regsz sg Rn Rm ext sh (val u) u)
    (hg : (e.gAt k).setIfInBounds Rt.toNat (val (seeReset s)) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k) (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.loadRStepR I hI invF words Site hCL hS4 hP hClean hDraws k D
    hdata hcf Dp see ks ks' hc x hx dsz regsz sg Rn Rt Rm ext sh hD hRn hRt val hsl hbind s t
    hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 hfgt
    (fun q hq => by rw [hrd q hq.low, hInv.view q hq, hview])
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) hconds⟩

/-! ## 7. Unsigned-Offset Store Step (`hM_st`) -/

theorem hM_st (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hsl : ∀ u, Site k u → siteStoreUB (words k) see dsz Rn off u)
    (va : BitVec 64) (fb : Nat → BitVec 8) (hva : KitStore.storeVAB Rn off s.regs = va)
    (hmem : (va, IsaWitness.Forms.Impl.LdstKit.dbytes dsz) ∈ e.stores)
    (hbytes : ∀ j < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
      (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)).extractLsb' (8 * j) 8 = fb j)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q =
      Push.Ent.wr (e.viewAt k) va (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) fb q)
    (hconds : UserKept s.regs t.regs → Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  subst hva
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  obtain ⟨hpc, hgt, hkV, hfr, hrb⟩ := Step.storeStepB I hI invF words Site hCL hS4 hP hClean
    hDraws k D hdata hcf E see ks hc x hx dsz Rn Rt off hE hsl s t hR hcyc hInv.rdd
    (hInv.wna _ hmem) hcfg
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 hfgt (fun q hq => ?_)
    (fun q hq hnf => by rw [hfr q hq (hnf _ hmem), Step.el0ReadByte_seeReset]) (hconds hkV.1)⟩
  rw [hview]
  unfold Push.Ent.wr
  by_cases h : (q - KitStore.storeVAB Rn off s.regs).toNat < IsaWitness.Forms.Impl.LdstKit.dbytes dsz
  · simp only [h, ↓reduceIte]
    have hq' : q = KitStore.storeVAB Rn off s.regs +
        BitVec.ofNat 64 (q - KitStore.storeVAB Rn off s.regs).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    conv => lhs; rw [hq']
    rw [hrb _ h, hbytes _ h]
  · simp only [h, ↓reduceIte]
    rw [hfr q hq.low (fun hf => h (inFoot_lt_of_store hok hmem hq hf)), hInv.view q hq]

/-! ## 8. Prologue `STP` Pre-Index Step (`hM_stpPre`, step 0) -/

theorem hM_stpPre (e : Ent) (hok : e.Ok) (s0 s t : State)
    (x : Forms.LoadStore.StpPre.Fields)
    (hcf : classifyForm (words 0) = some Forms.LoadStore.StpPre.form)
    (hx : Forms.LoadStore.StpPre.encode x = words 0)
    (hsf : x.sf = 1#1) (hwb : Forms.LoadStore.StpPre.ovST x = false)
    (hRn : x.Rn = 31#5)
    (hsl : ∀ u, Site 0 u → siteStpPre (words 0) x u)
    (hva : KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x = e.spF)
    (hbytes : ∀ j < 16,
      (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
        (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)).extractLsb' (8 * j) 8 =
        Push.Ent.le (e.g0[30] ++ e.g0[29]) j)
    (hInv : Inv e s0 0 s)
    (hR : Ready I hI (real := real) invF words Site 0 (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words 0))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 0 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  have hna : KitMem.WriteNoAlias (seeReset s)
      (KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.StpPre.offset x)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, Push.pbytes2_64]; exact hInv.wna (e.spF, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpPreStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 0 x s t hcf hx hsf hwb hsl hR hcyc hInv.rdd hna hcfg
  have hk := Step.stpPreKeep I hI invF words Site hCL hS4 hP hClean hDraws 0 x s t hcf hx hsf hwb
    hsl hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc ?_ ?_ hk.1 hk.2 hfgt (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [Push.pbytes2_64]; exact hnf (e.spF, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset])
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, hRn, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hInv.gpr]; rfl
  · rw [hspt, show x.Rn.toNat = 31 by rw [hRn]; rfl, ite_eq_left_of_eq_true _ _ (eq_true rfl), hva]; rfl
  · show _ = Push.Ent.wr e.V e.spF 16 (Push.Ent.le (e.g0[30] ++ e.g0[29])) q
    unfold Push.Ent.wr
    by_cases h : (q - e.spF).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.spF + BitVec.ofNat 64 (q - e.spF).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      conv => lhs; rw [hq']
      rw [hrb _ (by rw [Push.pbytes2_64]; exact h), hbytes _ h]
    · simp only [h, ↓reduceIte]
      have hnf : ¬ KitMem.InFoot e.spF (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q := by
        rw [Push.pbytes2_64]
        exact fun hf => h (inFoot_lt_of_store hok (by simp [Ent.stores]) hq hf)
      rw [hfr q hq.low hnf, hInv.view q hq]; rfl

/-! ## 9. Prologue `STP` Offset Step (`hM_stpOff`, steps 1, 2, 3) -/

theorem hM_stpOff (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat)
    (x : Forms.LoadStore.StpOffset.Fields)
    (hcf : classifyForm (words k) = some Forms.LoadStore.StpOffset.form)
    (hx : Forms.LoadStore.StpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.StpOffset.ovST x = false)
    (hsl : ∀ u, Site k u → siteStpOff (words k) x u)
    (va : BitVec 64) (fb : Nat → BitVec 8)
    (hva : KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.StpOffset.offset x = va)
    (hmem : (va, 16) ∈ e.stores)
    (hbytes : ∀ j < 16,
      (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt s.regs)
        (IsaWitness.Forms.Impl.LdstKit.storeData 64 x.Rt2 s.regs)).extractLsb' (8 * j) 8 = fb j)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = Push.Ent.wr (e.viewAt k) va 16 fb q)
    (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  have hna : KitMem.WriteNoAlias (seeReset s)
      (KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.StpOffset.offset x)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, Push.pbytes2_64]; exact hInv.wna (va, 16) hmem
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws k x s t hcf hx hsf hov hsl hR hcyc hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws k x s t hcf hx hsf hov
    hsl hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hspt, hInv.sp, hsp]) hk.1 hk.2 hfgt (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [Push.pbytes2_64]; exact hnf (va, 16) hmem), Step.el0ReadByte_seeReset])
    hconds⟩
  rw [hview]
  unfold Push.Ent.wr
  by_cases h : (q - va).toNat < 16
  · simp only [h, ↓reduceIte]
    have hq' : q = va + BitVec.ofNat 64 (q - va).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    conv => lhs; rw [hq']
    rw [hrb _ (by rw [Push.pbytes2_64]; exact h), hbytes _ h]
  · simp only [h, ↓reduceIte]
    have hnf : ¬ KitMem.InFoot va (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q := by
      rw [Push.pbytes2_64]
      exact fun hf => h (inFoot_lt_of_store hok hmem hq hf)
    rw [hfr q hq.low hnf, hInv.view q hq]

/-! ## 10. Epilogue `LDP` Offset Step (`hM_ldp`, steps 41, 42, 43) -/

theorem hM_ldp (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat)
    (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : State → BitVec 64)
    (hcf : classifyForm (words k) = some Forms.LoadStore.LdpOffset.form)
    (hx : Forms.LoadStore.LdpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdpB (words k) x (lo u) (hi u) u)
    (hg : ((e.gAt k).setIfInBounds x.Rt.toNat (lo (seeReset s))).setIfInBounds
      x.Rt2.toNat (hi (seeReset s)) = e.gAt (k + 1))
    (hsp : e.spAt (k + 1) = e.spAt k) (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepRB I hI invF words Site hCL hS4 hP hClean hDraws k x
    lo hi s t hcf hx hsf hov hRt hRt2 hsl hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 hfgt
    (fun q hq => by rw [hrd q hq.low, hInv.view q hq, hview])
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) hconds⟩

/-! ## 11. Epilogue `LDP` Post-Index Step (`hM_ldpPost`, step 44) -/

theorem hM_ldpPost (e : Ent) (hok : e.Ok) (s0 s t : State)
    (x : Forms.LoadStore.LdpPost.Fields) (lo hi : State → BitVec 64)
    (hcf : classifyForm (words 44) = some Forms.LoadStore.LdpPost.form)
    (hx : Forms.LoadStore.LdpPost.encode x = words 44)
    (hsf : x.sf = 1#1) (hov : Forms.LoadStore.LdpPost.ovLDP x = false)
    (hwb : Forms.LoadStore.LdpPost.ovWB x = false)
    (hRn : x.Rn = 31#5) (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site 44 u → siteLdpPost (words 44) x (lo u) (hi u) u)
    (hsp' : KitLdpPost.baseVal x.Rn s.regs + Forms.LoadStore.LdpPost.offset x = e.sp)
    (hg : ((e.gAt 44).setIfInBounds x.Rt.toNat (lo (seeReset s))).setIfInBounds
      x.Rt2.toNat (hi (seeReset s)) = e.gAt 45)
    (hview : ∀ q, e.viewAt 45 q = e.viewAt 44 q)
    (hInv : Inv e s0 44 s)
    (hR : Ready I hI (real := real) invF words Site 44 (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words 44))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 45 t := by
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 44 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav' hcyc
  have hfgt := fgt_of_agree (next_agree B hav' hcyc) hInv.fgt
  obtain ⟨hpc, hgt, hspt, hrd⟩ := Step.ldpPostStepR I hI invF words Site hCL hS4 hP hClean hDraws
    44 x lo hi s t hcf hx hsf hwb hov hRt hRt2 hsl hR hcyc hInv.rdd hcfg
  have hk := Step.ldpPostKeep I hI invF words Site hCL hS4 hP hClean hDraws 44 x lo hi s t
    hcf hx hsf hwb hov hsl hR hcyc
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc ?_ ?_ hk.1 hk.2 hfgt
    (fun q hq => by rw [hrd q hq.low, hInv.view q hq, hview])
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, show x.Rn.toNat = 31 by rw [hRn]; rfl, ite_eq_left_of_eq_true _ _ (eq_true rfl), hInv.gpr, hg]
  · rw [hspt, show x.Rn.toNat = 31 by rw [hRn]; rfl, ite_eq_left_of_eq_true _ _ (eq_true rfl), hsp']; rfl

/-! ## 12. `RET` Step (`hM_ret`, steps 38 and 45) -/

theorem hM_ret (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat)
    (hcf : classifyForm (words k) = some Forms.Branch.RET.form)
    (hx : Forms.Branch.RET.encode Push.xRet = words k)
    (hsr : ∀ u, Site k u → siteRet (words k) u)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF rebuildAvoid (words k))
    (hcyc : UserCycle real invF s t)
    (hconds : Conds (k + 1) t) :
    t.regs._PC = s.regs.gpr[30] ∧ Inv e s0 (k + 1) t := by
  obtain ⟨hpc, hgt, hkV, sExec, ⟨sF, drawn, reach⟩, hm⟩ :=
    Step.retStepF I hI invF words Site hCL hS4 hP hClean hDraws k Push.xRet s t hcf hx rfl hsr
      hR hcyc
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  obtain ⟨-, -, -, hcfg⟩ := Push.Inv.hops B hav hcyc
  have hfgt := fgt_of_agree (next_agree B hav hcyc) hInv.fgt
  refine ⟨hpc, Inv.next hok hInv B hav hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.1.2.2.2.2.2.2 hkV.2 hfgt
    (fun q hq => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview])
    (fun q _ _ => by rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    hconds⟩

end StepKit
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
