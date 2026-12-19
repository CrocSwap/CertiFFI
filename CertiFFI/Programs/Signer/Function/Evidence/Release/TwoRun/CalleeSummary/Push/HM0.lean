/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Alu
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Flags
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.GAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid1
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.TraceNext
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Avoid0
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Bytes
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.TraceRun
/-!
# `Release.TwoRun.CalleeSummary.Push.HM0`: the trace invariant's register steps (D2309 C1)

`hM` of `TraceRun.trace_user_run` at the register steps 2, 4, 5, 6, 9, 12, 13 (`mov`, `mov`,
`add`, `cmp`, `cmp`, `add`, `add`). Each comes from three facts:
- the step lemma and its user frame (`Push.Alu`);
- the byte view kept (`Step.bytes_of_reach`);
- `Inv.next`.

All are assembled by `hM_reg`. The two compares give the next branch's condition (`Push.Flags`).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The inventory the push certificate runs at. -/
abbrev invF : InventoryWitnesses := IsaWitness.Release.Export.FormInventory.fullInventory

/-- `cmp x8, x9`'s flags are `SUBS X8, X9`'s. -/
theorem cmpX8X9_flags (g : Vector (BitVec 64) 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.result true true cmpX8X9 (KitL1.onGpr g)).2 =
      (ArmFull.Functions.AddWithCarry g[8] (~~~g[9]) 1#1).2 := by
  simp [IsaWitness.Forms.Impl.Forms.AddSubShift.result, cmpX8X9, KitL1.rd64_G, KitL1.rd64G,
    KitL1.onGpr, IsaWitness.Forms.Impl.Forms.AddSubShift.decShift,
    IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    IsaWitness.Forms.Impl.Forms.AddSubImm.cin]
  rw [show g[9] <<< (0 : Int) = g[9] from BitVec.shiftLeft_zero g[9]]

/-- A write to register 31 leaves the 31 GPRs unchanged. -/
theorem set31 (g : Vector (BitVec 64) 31) (v : BitVec 64) : g.setIfInBounds 31 v = g := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_setIfInBounds]
  simp only [ite_eq_right_iff]
  omega

/-- `cmp w8, #1` with `W8 = 1`: `Z = 1`. -/
theorem cmpW8_z (u : IsaWitness.Std.UserView.UserRegs) (h : u.gpr 8 = (1#32).setWidth 64) :
    Sail.BitVec.extractLsb (KitL1.addSubImmU true cmpW8 u).2 2 2 = 1#1 := by
  simp only [KitL1.addSubImmU, KitL1.op64U, cmpW8]
  simp [h, IsaWitness.Forms.Impl.Forms.AddSubImm.immOf32,
    IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, IsaWitness.Forms.Impl.Forms.AddSubImm.cin]
  decide +kernel

section HM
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

/-- **A register step of the trace invariant**: from the step's `RegOut` and user frame, the
GPR write on the trajectory, `SP_EL0` and the view unchanged on it. -/
theorem hM_reg (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (CertiFFI.Card.Rules.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t) {d : Nat} {v : BitVec 64} {fl : BitVec 4}
    (hout : Step.RegOut (words k) s t d v fl)
    (hk : (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
      SvebM1b.ExtraKept s.regs t.regs)
    (hg : s.regs.gpr.setIfInBounds d v = e.gAt (k + 1)) (hsp : e.spAt (k + 1) = e.spAt k)
    (hview : ∀ q, e.viewAt (k + 1) q = e.viewAt k q)
    (hls : k + 1 = 7 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 9#4 t.regs.PSTATE = true)
    (heq : k + 1 = 10 →
      IsaWitness.Forms.Impl.Forms.Conditional.holds 0#4 t.regs.PSTATE = true) :
    Inv e s0 (k + 1) t := by
  obtain ⟨-, hgt, -, hspt, -, -, sExec, ⟨sF, drawn, reach⟩, hm⟩ := hout
  obtain ⟨_, _, H, -⟩ := id hR
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B hav' hcyc
  refine Inv.next hok hInv B hav' hcyc (hgt.trans hg) (by rw [hspt, hInv.sp, hsp]) hk.1 hk.2
    (fun q hq => ?_)
    (fun q _ _ => by
      rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, Step.el0ReadByte_seeReset])
    hls heq
  rw [Step.bytes_of_reach hCL hS4 H reach hInv.rdd hm hcfg q, hInv.view q hq, hview]

/-- **Trace step 2** (`mov x29, sp`). -/
theorem hM2 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 2 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := movX29Step I hI invF words Site hCL hS4 hP hClean hDraws 2 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 2 hInv hR hav_2 hcyc hout
    (movX29Keep I hI invF words Site hCL hS4 hP hClean hDraws 2 rfl (fun u h => h) s t hR hcyc)
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  rw [movX29_val, hInv.gpr]
  show _ = (e.gAt 2).setIfInBounds 29 (e.sp - 32#64)
  congr 1
  exact hInv.sp

/-- **Trace step 4** (`mov w19, w1`). -/
theorem hM4 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 4 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := movW19Step I hI invF words Site hCL hS4 hP hClean hDraws 4 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR hav_4 hcyc hout
    (movW19Keep I hI invF words Site hCL hS4 hP hClean hDraws 4 rfl (fun u h => h) s t hR hcyc)
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, movW19_val, hInv.gpr, e.g4_1]
  rfl

/-- **Trace step 5** (`add x8, x8, #1`). -/
theorem hM5 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := addX8Step I hI invF words Site hCL hS4 hP hClean hDraws 5 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 5 hInv hR hav_5 hcyc hout
    (addX8Keep I hI invF words Site hCL hS4 hP hClean hDraws 5 rfl (fun u h => h) s t hR hcyc)
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  rw [addX8_val]
  show s.regs.gpr.setIfInBounds 8 (s.regs.gpr[8] + 1#64) = _
  rw [hInv.gpr, e.g5_8]
  rfl

/-- **Trace step 6** (`cmp x8, x9`): with room (`n + 1 ≤ c`), `B.LS` holds next. -/
theorem hM6 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 6 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := cmpX8X9Step I hI invF words Site hCL hS4 hP hClean hDraws 6 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 6 hInv hR hav_6 hcyc hout
    (cmpX8X9Keep I hI invF words Site hCL hS4 hP hClean hDraws 6 rfl (fun u h => h) s t hR hcyc)
    ?_ rfl (fun _ => rfl) (fun _ => ?_) (fun h => absurd h (by decide))⟩
  · rw [set31, hInv.gpr]; rfl
  · obtain ⟨-, -, ⟨-, hZ, hC, -⟩, -⟩ := hout
    apply ls_of_flags
    rw [hC, hZ, KitL1.gprVec_projRegs, cmpX8X9_flags, hInv.gpr, e.g6_8, e.g6_9]
    apply subs_ls
    have := hok.room
    have := e.c.isLt
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega

/-- **Trace step 12** (`add x9, x0, x8`). -/
theorem hM12 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 12 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 13 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := addX9Step I hI invF words Site hCL hS4 hP hClean hDraws 12 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 12 hInv hR hav_19 hcyc hout
    (addX9Keep I hI invF words Site hCL hS4 hP hClean hDraws 12 rfl (fun u h => h) s t hR hcyc)
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, addX9_val, hInv.gpr, e.g12_0, e.g12_8]
  rfl

/-- **Trace step 13** (`add x8, x8, #1`). -/
theorem hM13 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 13 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 14 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := addX8Step I hI invF words Site hCL hS4 hP hClean hDraws 13 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 13 hInv hR hav_20 hcyc hout
    (addX8Keep I hI invF words Site hCL hS4 hP hClean hDraws 13 rfl (fun u h => h) s t hR hcyc)
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  rw [addX8_val]
  show s.regs.gpr.setIfInBounds 8 (s.regs.gpr[8] + 1#64) = _
  rw [hInv.gpr, e.g13_8]
  rfl

/-- **Trace step 9** (`cmp w8, #1`): with `m_rc = 1`, `B.EQ` holds next. -/
theorem hM9 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 10 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := cmpW8Step I hI invF words Site hCL hS4 hP hClean hDraws 9 rfl (fun u h => h) s t
    hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 9 hInv hR hav_14 hcyc hout
    (cmpW8Keep I hI invF words Site hCL hS4 hP hClean hDraws 9 rfl (fun u h => h) s t hR hcyc)
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide)) (fun _ => ?_)⟩
  · rw [set31, hInv.gpr]; rfl
  · obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    apply eq_of_flags
    rw [hZ]
    apply cmpW8_z
    show s.regs.gpr[8] = _
    rw [hInv.gpr, e.g9_8, hok.rc1]

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
