/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrame

/-!
# `Release.Export.SvebLdpAgree`: the LDP cycle keeps every non-GPR location off its footprints

CT0 (boss; irqwitness spec 20261216T230111Z-897a): `ldp_agreeR`, the location-wise twin of
`SvebUserFrame.ldp_userR` under the same hypotheses. A location outside the cycle's reach
footprints (`prefixFp`, `fetchFp`, `userMidFp`), outside `endFp`, overlapping no general register,
and not `SEE` (`Loc.bInt .SEE`) is the same in `t` as in `s`. The SPE sample registers that the
load's SPE tail writes (`LdstKit.speFp`) lie in `userMidFp`. Route: `ldp_instr`'s `ReachExec`
witness with `InstrFrame.reachExec_agree` (start to executing state), the `SEE` write, the
planned read (registers unchanged, `PlannedReadPost`), `pairRegs` (two general-register writes and
the SPE tail) and the cycle end (`endFp`).
-/

open IsaWitness.Release.Export.SvebM1b (PlannedReadPost reachFetchHyp)
@[expose] public section
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
  (agree_refl agree_trans agree_of_restore)

section AgreeR
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

/-- A 64-bit general-register write keeps every location that overlaps no general register. -/
theorem agree_writeX64 {l : Loc} (hg : ∀ i, (Loc.gpr i).overlaps l = false) (d : BitVec 5)
    (v : BitVec 64) (r : Regs) :
    Agree [l] r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r) := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split
  · exact agree_refl
  · rename_i hd
    exact agree_of_restore (Forms.System.PacHint.output_frame ⟨d.toNat, by omega⟩ v r)
      (fun y hy => by
        rw [List.mem_singleton] at hy
        subst hy
        exact hg _)

/-- `pairRegs` keeps every location outside the general registers and the SPE sample
registers. -/
theorem agree_pairRegs {l : Loc} (hg : ∀ i, (Loc.gpr i).overlaps l = false)
    (hspe : ∀ y ∈ IsaWitness.Forms.Impl.LdstKit.speFp, y.overlaps l = false)
    (Rt Rt2 : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    Agree [l] r (pairRegs Rt Rt2 v r) := by
  unfold pairRegs
  dsimp only
  have h2 : ∀ a b : BitVec 64, Agree [l] r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2 b
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt a r)) :=
    fun a b => agree_trans (agree_writeX64 hg Rt a r) (agree_writeX64 hg Rt2 b _)
  split
  · exact agree_trans (h2 _ _) (agree_of_restore (IsaWitness.Forms.Impl.LdstKit.spe_frames _) hspe)
  · exact h2 _ _

end AgreeR

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **`ldp_agreeR`**: `ldp_userR`'s cycle keeps every location off its reach and end footprints
that is not a general register or `SEE`. -/
theorem ldp_agreeR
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
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (_hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (hx :
        IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (_hRt : x.Rt.toNat ≠ 31) (_hRt2 : x.Rt2.toNat ≠ 31) (lo hi : BitVec 64)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set
          IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
            s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
            + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex
                s0.regs))
                (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∀ l : Loc, (∀ y ∈ InstrFrame.prefixFp ++ InstrFrame.fetchFp ++
        IsaWitness.ModelIface.Step.S3ExecChain.userMidFp ++ InstrFrame.endFp,
          y.overlaps l = false) →
      (∀ i, (Loc.gpr i).overlaps l = false) → (Loc.bInt .SEE).overlaps l = false →
      Agree [l] s.regs t.regs := by
  obtain ⟨sExec, st, t1, sMid, v, ⟨sF, drawn, hre⟩, -, est, -, ⟨hPv, -⟩, -, hm, -, ha⟩ :=
    ldp_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hne hRn hpure
      (fun v st t => PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs
          + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi)
      (fun s0 hr => by
        obtain ⟨hb, hl, hbe, hbind, hc⟩ := hreach s0 hr
        refine ⟨hb, hl, fun st D e m => ?_⟩
        have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs =
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs := by rw [e]; rfl
        rw [← hva]
        have hc' := hc st D e m
        rw [← hva] at hc'
        obtain ⟨v, t, hrun, hpost⟩ := plannedRead_run hc'
        exact ⟨v, t, hrun, hpost, by rw [e]; exact hbe, hbind st t v e m (hva ▸ hpost)⟩)
      InstrFrame.endFp hend
  intro l h1 hg hsee
  have hspe : ∀ y ∈ IsaWitness.Forms.Impl.LdstKit.speFp, y.overlaps l = false := fun y hy =>
    h1 y (by
      simp only [IsaWitness.Forms.Impl.LdstKit.speFp, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl | rfl <;>
        simp [IsaWitness.ModelIface.Step.S3ExecChain.userMidFp])
  have hA1 : Agree [l] s.regs sExec.regs :=
    InstrFrame.reachExec_agree (ls := [l]) (fun l' hl' y hy => by
      rw [List.mem_singleton] at hl'
      subst hl'
      exact h1 y (List.mem_append_left _ hy)) hS4 (reachFetchHyp H) hre
  have hA2 : Agree [l] sExec.regs st.regs := by
    rw [est]
    exact agree_of_restore (IsaWitness.Forms.Impl.BtiStep.see_frames _ sExec.regs) (fun y hy => by
      simp only [IsaWitness.Forms.Impl.BtiStep.seeFootprint, List.mem_singleton] at hy
      subst hy
      exact hsee)
  have hA3 : Agree [l] st.regs sMid.regs := by
    rw [hm, hPv.1]
    exact agree_pairRegs hg hspe _ _ _ _
  exact agree_trans hA1 (agree_trans hA2 (agree_trans hA3
    (ha l (fun y hy => h1 y (List.mem_append_right _ hy)))))

end CertiFFI.Card.Rules.Release.Export.SvebM1b
