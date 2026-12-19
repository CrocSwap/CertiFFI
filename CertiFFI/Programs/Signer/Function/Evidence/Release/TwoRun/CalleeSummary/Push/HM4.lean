/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HM3
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.View
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Cases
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
# `Release.TwoRun.CalleeSummary.Push.HM4`: the trace invariant's pair steps (D2309 C1)

`hM` of `TraceRun.trace_user_run` at the pair steps: step 0 (`stp x29, x30, [sp, #-32]!`, the frame
push), step 3 (`ldp x8, x9, [x0, #8]`, size and capacity) and step 17 (`ldp x29, x30, [sp], #32`,
    the
frame pop). The vector/extra frame comes from `Step.PairCycle` for the SP-writing forms.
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



theorem pbytes2_64 : IsaWitness.Forms.Impl.LdstKit.pbytes2 64 = 16 := by decide

/-- A 64-bit store datum is the register. -/
theorem sdv (r : Regs) (Rt : BitVec 5) (hRt : Rt.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt r = r.gpr[Rt.toNat]'hRt := by
  have h31 : Rt.toNat ≠ 31 := by omega
  simp [IsaWitness.Forms.Impl.LdstKit.storeData, cwE, h31, hRt]

/-- Byte `j` of an `STP` pair datum. -/
theorem stp_byte (d1 d2 : BitVec 64) (j : Nat) (hj : j < 16) :
    (KitStp.stpLE d1 d2).extractLsb' (8 * j) 8 = Ent.le (d2 ++ d1) j := by
  have hlo : ∀ k < 64, (KitStp.stpLE d1 d2).getLsbD k = d1.getLsbD k := fun k hk => by
    have := congrArg (fun v => BitVec.getLsbD v k) (KitStp.stpLE_lo d1 d2)
    simpa [BitVec.getLsbD_extractLsb', hk] using this
  have hhi : ∀ k < 64, (KitStp.stpLE d1 d2).getLsbD (64 + k) = d2.getLsbD k := fun k hk => by
    have := congrArg (fun v => BitVec.getLsbD v k) (KitStp.stpLE_hi d1 d2)
    simpa [BitVec.getLsbD_extractLsb', hk] using this
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ent.le, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  by_cases h : 8 * j + i < 64
  · rw [hlo _ h]; simp [h]
  · have := hhi (8 * j + i - 64) (by omega)
    rw [show 64 + (8 * j + i - 64) = 8 * j + i by omega] at this
    rw [this]; simp [h]

/-- The low and high halves of `le (a ++ b)`. -/
theorem le_app_lo (a b : BitVec 64) (j : Nat) (hj : j < 8) : Ent.le (a ++ b) j = Ent.le b j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ent.le, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  simp [show 8 * j + i < 64 by omega]

theorem le_app_hi (a b : BitVec 64) (j : Nat) (hj : j < 8) :
    Ent.le (a ++ b) (8 + j) = Ent.le a j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Ent.le, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  simp [show ¬ 8 * (8 + j) + i < 64 by omega, show 8 * (8 + j) + i - 64 = 8 * j + i by omega]

/-- `[x0 + 8]` (the size) at a site through step 15. -/
theorem rdv_n {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s) (hk : k ≤ 15) :
    rdv 8 (seeReset s) (KitLdpPost.baseVal 0#5 (seeReset s).regs + 8#64) = e.n := by
  rw [base0 hI (by omega)]
  apply rdv_eq
  intro j hj
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) by
    apply BitVec.eq_of_toNat_eq; simp <;> omega]
  rw [hI.rdHdr hok hk (8 + j) (by omega), ← show (8#64 : BitVec 64) + BitVec.ofNat 64 j =
    BitVec.ofNat 64 (8 + j) by apply BitVec.eq_of_toNat_eq; simp <;> omega, ← BitVec.add_assoc]
  exact hok.vN j hj

/-- `[x0 + 16]` (the capacity) at a site through step 15. -/
theorem rdv_c {e : Ent} {s0 s : State} {k : Nat} (hok : e.Ok) (hI : Inv e s0 k s) (hk : k ≤ 15) :
    rdv 8 (seeReset s) (KitLdpPost.baseVal 0#5 (seeReset s).regs + 16#64) = e.c := by
  rw [base0 hI (by omega)]
  apply rdv_eq
  intro j hj
  rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (16 + j) by
    apply BitVec.eq_of_toNat_eq; simp <;> omega]
  rw [hI.rdHdr hok hk (16 + j) (by omega), ← show (16#64 : BitVec 64) + BitVec.ofNat 64 j =
    BitVec.ofNat 64 (16 + j) by apply BitVec.eq_of_toNat_eq; simp <;> omega, ← BitVec.add_assoc]
  exact hok.vC j hj

/-- The saved `X29` at step 17. -/
theorem rdv_fp {e : Ent} {s0 s : State} (hok : e.Ok) (hI : Inv e s0 17 s) :
    rdv 8 (seeReset s) (KitLdpPost.baseVal 31#5 (seeReset s).regs) = e.g0[29] := by
  rw [base31 hI (by decide) (by decide)]
  apply rdv_eq
  intro j hj
  have := hok.spLo
  rw [hI.view _ (KitMem.Untagged.of_lt ?_), e.viewAt_fp hok 17 j (by decide) (by omega),
    le_app_lo _ _ j hj]
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp
  omega

/-- The saved `X30` at step 17. -/
theorem rdv_lr {e : Ent} {s0 s : State} (hok : e.Ok) (hI : Inv e s0 17 s) :
    rdv 8 (seeReset s) (KitLdpPost.baseVal 31#5 (seeReset s).regs + 8#64) = e.g0[30] := by
  rw [base31 hI (by decide) (by decide)]
  apply rdv_eq
  intro j hj
  have := hok.spLo
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) by
    apply BitVec.eq_of_toNat_eq; simp <;> omega]
  rw [hI.view _ (KitMem.Untagged.of_lt ?_), e.viewAt_fp hok 17 (8 + j) (by decide) (by omega),
    le_app_hi _ _ j hj]
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  simp
  omega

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

/-- **Trace step 0** (`stp x29, x30, [sp, #-32]!`): the frame push. -/
theorem hM0 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 0 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 0 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_0
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B hav' hcyc
  have hva : KitLdpPost.baseVal xStp.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset xStp = e.sp - 32#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset xStp =
        0xffffffffffffffe0#64 := by decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal xStp.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset xStp)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, pbytes2_64]; exact hInv.wna (e.sp - 32#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpPreStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 0 xStp s t (by decide +kernel) enc_0 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpPreKeep I hI invF words Site hCL hS4 hP hClean hDraws 0 xStp s t
    (by decide +kernel) enc_0 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc ?_ ?_ hk.1 hk.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_64]; exact hnf (e.sp - 32#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  · rw [hgt, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hInv.gpr]; rfl
  · rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hva]; rfl
  · show _ = Ent.wr e.V (e.sp - 32#64) 16 (Ent.le (e.g0[30] ++ e.g0[29])) q
    unfold Ent.wr
    by_cases h : (q - (e.sp - 32#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 32#64 + BitVec.ofNat 64 (q - (e.sp - 32#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      rw [hrb _ (by rw [pbytes2_64]; exact h), stp_byte _ _ _ h, sdv _ _ (by decide),
        sdv _ _ (by decide), hInv.gpr]
      rfl
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 32#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← pbytes2_64]; exact hf)))), hInv.view q hq]
      rfl

/-- **Trace step 3** (`ldp x8, x9, [x0, #8]`): size and capacity. -/
theorem hM3 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 3 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 4 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 3 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_3
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B hav' hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepR I hI invF words Site hCL hS4 hP hClean hDraws 3
    xLdp (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 8#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 16#64)) s t (by decide +kernel) enc_3 rfl
    (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.1.2.2.2.2.2.2 hkV.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]
    show ((e.gAt 3).setIfInBounds 8 (rdv 8 (seeReset s)
      (KitLdpPost.baseVal 0#5 (seeReset s).regs + 8#64))).setIfInBounds 9
      (rdv 8 (seeReset s) (KitLdpPost.baseVal 0#5 (seeReset s).regs + 16#64)) = _
    rw [rdv_n hok hInv (by decide), rdv_c hok hInv (by decide)]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

/-- **Trace step 17** (`ldp x29, x30, [sp], #32`): the frame pop. -/
theorem hM17 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 17 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 18 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 17 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_24
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B hav' hcyc
  obtain ⟨hpc, hgt, hspt, hrd⟩ := Step.ldpPostStepR I hI invF words Site hCL hS4 hP hClean
    hDraws 17 xLdpPost (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_24
    rfl (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have hk := Step.ldpPostKeep I hI invF words Site hCL hS4 hP hClean hDraws 17 xLdpPost
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_24
    rfl (by decide) (by decide) (fun u h => h) hR hcyc
  refine ⟨hpc, Inv.next hok hInv B hav' hcyc ?_ ?_ hk.1 hk.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))⟩
  · rw [hgt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hInv.gpr]
    show ((e.gAt 17).setIfInBounds 29 (rdv 8 (seeReset s)
      (KitLdpPost.baseVal 31#5 (seeReset s).regs))).setIfInBounds 30
      (rdv 8 (seeReset s) (KitLdpPost.baseVal 31#5 (seeReset s).regs + 8#64)) = _
    rw [rdv_fp hok hInv, rdv_lr hok hInv]
    rfl
  · have ho : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.offset xLdpPost = 32#64 := by
      decide +kernel
    rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), ho]
    show s.regs.SP_EL0 + 32#64 = _
    rw [hInv.sp]
    show e.sp - 32#64 + 32#64 = e.sp
    bv_omega
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

end HM
end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
