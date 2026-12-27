/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SvebLdp
public import CertiFFI.Card.Rules.Cycle.Interface.ProgramRun
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import CertiFFI.Card.Execution.Proof.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection
import IsaWitness.Release.Export.UserSveReached

/-!
# `Release.Export.SvebLdpStep`: an `.instr` cycle of `ldp` (Doug D1746; M1b B1b-1a)

For a cycle `InstrCycle s t` whose fetched word `w` decodes to `ldp` (64-bit, signed offset,
`Xn ≠ SP`, `Xt ≠ Xt2`): the executing state `sExec` has the start state's user registers (User), the
paired read runs from a state `st` with `sExec`'s post-prefix registers and memory and meets the
read hypothesis `P`, `sMid` has `pairRegs` of the post-read registers, and the end of the
instruction keeps every location outside `endFp` (`hend`, M1a P5-1 `endAgree`).

Hypothesis kinds: `hP`, `hClean`, `hDraws` are release facts (supplied argument-free by the release
chain at `s3Canon`); `hend` and `hfw` are discharged by `SvebStepHyps.hend_of` / `hfw_of_fetch`;
`hpure` is `pure_AccessDescriptor`; the rest are card facts.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

theorem ldp_instr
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
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn
          s0.regs + Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)) true)).run st =
          .ok v t ∧ P v st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ sMid.mem = t1.mem ∧
      sMid.regs = pairRegs x.Rt x.Rt2 v t1.regs ∧ EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.LoadStore.LdpOffset.data rfl w' hcf x hx
        (fun p => ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix
          Forms.LoadStore.LdpOffset.form.seeIndex []
          (IsaWitness.Forms.Impl.EodCases.eodW b (ldpProg x)))
        (ldp_shape x hsf hne real) d' hd' c' hc'
    obtain ⟨hb0, hl0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, v, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        ldp_case_run real x hRn _ (hshape d hd cs hcs) sExec hb0 hl0 hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, v, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, _, hok, _, _⟩ :=
        ldp_case_run real x hRn _ (hshape d0 hd0 c0' hc0') sX hb0 hl0 hpure P hc0
      rw [hok] at herr
      cases herr

/-- `writeX64` and `speGPR` keep the PC, `__BranchTaken` and `PSTATE`. -/
theorem writeX64_frame (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r)._PC = r._PC ∧
    Register.__BranchTaken.get (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r) =
      Register.__BranchTaken.get r ∧
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r).PSTATE = r.PSTATE := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem speGPR_frame (r : Regs) : (IsaWitness.Forms.Impl.LdstKit.speGPR r)._PC = r._PC ∧
    Register.__BranchTaken.get (IsaWitness.Forms.Impl.LdstKit.speGPR r) =
      Register.__BranchTaken.get r ∧
    (IsaWitness.Forms.Impl.LdstKit.speGPR r).PSTATE = r.PSTATE := ⟨rfl, rfl, rfl⟩

/-- `pairRegs` keeps the PC, `__BranchTaken` and the EL. -/
theorem pairRegs_frame (Rt Rt2 : BitVec 5) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 *
    8))
    (r : Regs) : (pairRegs Rt Rt2 v r)._PC = r._PC ∧
      Register.__BranchTaken.get (pairRegs Rt Rt2 v r) = Register.__BranchTaken.get r ∧
      (pairRegs Rt Rt2 v r).PSTATE.EL = r.PSTATE.EL := by
  have key : ∀ a b : BitVec 64,
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2 b
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt a r))._PC = r._PC ∧
      Register.__BranchTaken.get (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2 b
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt a r)) =
        Register.__BranchTaken.get r ∧
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt2 b
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt a r)).PSTATE = r.PSTATE := by
    intro a b
    obtain ⟨p1, q1, e1⟩ := writeX64_frame Rt a r
    obtain ⟨p2, q2, e2⟩ := writeX64_frame Rt2 b
      (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt a r)
    exact ⟨p2.trans p1, q2.trans q1, e2.trans e1⟩
  unfold pairRegs
  dsimp only
  obtain ⟨p, q, e⟩ := key _ _
  split
  · obtain ⟨p', q', e'⟩ := speGPR_frame _
    exact ⟨p'.trans p, q'.trans q, by rw [e', e]⟩
  · exact ⟨p, q, by rw [e]⟩

/-- **One `ldp` step.** Under `ldp_instr`'s hypotheses, with the cycle starting at EL0, the read
keeping the PC, `__BranchTaken` and the EL (`hframe`), and `__BranchTaken` clear after the prefix
(`__BranchTaken` clear after the prefix: `SveV1.reachedPc`): the PC advances by 4, and `t` agrees
with `pairRegs` of the post-read registers outside
`endFp`. -/
theorem ldp_step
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
    (hcf : classifyForm w = some Forms.LoadStore.LdpOffset.form)
    (x : Forms.LoadStore.LdpOffset.Fields) (hx : Forms.LoadStore.LdpOffset.encode x = w)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false)
    (hRn : x.Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8) → State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
        s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        ∃ v t, (Call.mem (Mem.Call.readP (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn
          s0.regs + Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)) true)).run st =
          .ok v t ∧ P v st t)
    (hframe : ∀ v st t, P v st t → t.regs._PC = st.regs._PC ∧
      Register.__BranchTaken.get t.regs = Register.__BranchTaken.get st.regs ∧
      t.regs.PSTATE.EL = st.regs.PSTATE.EL)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs ∧
      st.mem = sExec.mem ∧ P v st t1 ∧ t.mem = t1.mem ∧ t.regs._PC = s.regs._PC + 4#64 ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) →
        Agree [l] (pairRegs x.Rt x.Rt2 v t1.regs) t.regs := by
  have hfinal := hcyc.2.2.2
  obtain ⟨sExec, st, t1, sMid, v, hreach, hp, est, mst, hPv, hmm, hm, he, ha⟩ :=
    ldp_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hsf hne hRn hpure P hreach endFp
      hend
  obtain ⟨hWpc, hWbt, hWel⟩ := pairRegs_frame x.Rt x.Rt2 v t1.regs
  obtain ⟨hFpc, hFbt, hFel⟩ := hframe v st t1 hPv
  have hEL : sExec.regs.PSTATE.EL = 0#2 := by
    have h1 := he.elPreserved
    rw [hm, hWel, hFel, est] at h1
    rw [← hfinal, h1]
    rfl
  have hpc : sExec.regs._PC = s.regs._PC := by
    have h2 := congrArg UserRegs.pc hp
    simpa [projRegs, hEL, hs0] using h2
  refine ⟨sExec, st, t1, v, hp, est, mst, hPv, he.memPreserved.trans hmm, ?_,
    fun l hl => hm ▸ ha l hl⟩
  have h3 := he.pcAdvance
  rw [hm, hWbt, hWpc, hFbt, hFpc, est] at h3
  rw [h3]
  have hb : Register.__BranchTaken.get
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex sExec.regs) = false := by
    obtain ⟨_, _, r⟩ := hreach
    exact (IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ r).2
  rw [hb, ← hpc]
  rfl

end CertiFFI.Card.Rules.Release.Export.SvebM1b
