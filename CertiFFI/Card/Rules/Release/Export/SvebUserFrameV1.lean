/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import CertiFFI.Card.Rules.Release.Export.SvebUserFrame
public import CertiFFI.Card.Rules.Release.Export.SvebReachFrame

@[expose] public section
/-! [X] The extended user-register frame of a card's cycle (CardFrame `PreservedV1`, Doug yes).

`ExtraKept A B`: `B` has `A`'s `FPCR`, `PSTATE.DIT`, `PSTATE.SSBS`, `TPIDR_EL0` and
`TPIDRRO_EL0`. `UserKeptV1 := UserKept ∧ ExtraKept`. A card cycle keeps it under the hypotheses of
the `UserKept` twins: the executing state has the start's `FPCR` and TLS registers (`projRegs`) and
the start's whole `PSTATE` (`SvebReachFrame.reach_regs`); the instruction's own write touches none
of them; the cycle end writes only `endFp`, which avoids all five (`extraKept_of_endAgree`). -/
open CertiFFI.Card.Rules.Release.Export.ExcCallOk
set_option autoImplicit false

namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

/-- `B` keeps `A`'s `FPCR`, `PSTATE.DIT`, `PSTATE.SSBS`, `TPIDR_EL0` and `TPIDRRO_EL0`. -/
def ExtraKept (A B : Regs) : Prop :=
  B.FPCR = A.FPCR ∧ B.PSTATE.DIT = A.PSTATE.DIT ∧ B.PSTATE.SSBS = A.PSTATE.SSBS ∧
    B.bank_BitVec_64 .TPIDR_EL0 = A.bank_BitVec_64 .TPIDR_EL0 ∧
    B.bank_BitVec_64 .TPIDRRO_EL0 = A.bank_BitVec_64 .TPIDRRO_EL0

/-- The card cycle's user-register frame for `PreservedV1`: `UserKept` and `ExtraKept`. -/
def UserKeptV1 (A B : Regs) : Prop := UserKept A B ∧ ExtraKept A B

theorem extraKept_refl (A : Regs) : ExtraKept A A := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem extraKept_trans {A B C : Regs} (h1 : ExtraKept A B) (h2 : ExtraKept B C) :
    ExtraKept A C :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem userKeptV1_refl (A : Regs) : UserKeptV1 A A := ⟨userKept_refl A, extraKept_refl A⟩

theorem userKeptV1_trans {A B C : Regs} (h1 : UserKeptV1 A B) (h2 : UserKeptV1 B C) :
    UserKeptV1 A C :=
  ⟨userKept_trans h1.1 h2.1, extraKept_trans h1.2 h2.2⟩

/-- Agreement outside a footprint that avoids the five registers keeps them. -/
theorem extraKept_of_agree {fp : Footprint} {A B : Regs}
    (hf : ∀ y ∈ fp, y.overlaps (Loc.field .FPCR) = false)
    (hd : ∀ y ∈ fp, y.overlaps (Loc.pstate .DIT) = false)
    (hs : ∀ y ∈ fp, y.overlaps (Loc.pstate .SSBS) = false)
    (ht : ∀ y ∈ fp, y.overlaps (Loc.bBitVec_64 .TPIDR_EL0) = false)
    (hr : ∀ y ∈ fp, y.overlaps (Loc.bBitVec_64 .TPIDRRO_EL0) = false)
    (h : ∀ l : Loc, (∀ y ∈ fp, y.overlaps l = false) → Agree [l] A B) :
    ExtraKept A B := by
  have a1 := h _ hf _ (List.mem_singleton.mpr rfl)
  have a2 := h _ hd _ (List.mem_singleton.mpr rfl)
  have a3 := h _ hs _ (List.mem_singleton.mpr rfl)
  have a4 := h _ ht _ (List.mem_singleton.mpr rfl)
  have a5 := h _ hr _ (List.mem_singleton.mpr rfl)
  simp only [Loc.copy] at a1 a2 a3 a4 a5
  refine ⟨(congrArg Regs.FPCR a1).symm, ?_, ?_, ?_, ?_⟩
  · have := congrArg (fun q : Regs => q.PSTATE.DIT) a2
    simpa [PField.set, PField.get] using this.symm
  · have := congrArg (fun q : Regs => q.PSTATE.SSBS) a3
    simpa [PField.set, PField.get] using this.symm
  · have := congrArg (fun q : Regs => q.bank_BitVec_64 .TPIDR_EL0) a4
    simpa using this.symm
  · have := congrArg (fun q : Regs => q.bank_BitVec_64 .TPIDRRO_EL0) a5
    simpa using this.symm

/-- Agreement outside the cycle-end footprint keeps the five registers. -/
theorem extraKept_of_endAgree {A B : Regs}
    (h : ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] A B) :
    ExtraKept A B :=
  extraKept_of_agree (by decide) (by decide) (by decide) (by decide) (by decide) h

/-- A quiet call (agreement outside `CycleAmbient`) keeps the five registers. -/
theorem extraKept_of_ambient [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {a b : Regs} (h : Footprint.restore CycleAmbient a b = a) : ExtraKept a b :=
  extraKept_of_agree (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hl =>
      IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore h hl)

/-- `SEE` writes keep the five registers. -/
theorem extraKept_see (see : Int) (r : Regs) : ExtraKept r (Register.SEE.set see r) :=
  extraKept_refl r

/-- A 64-bit general-register write keeps the five registers. -/
theorem extraKept_writeX64 (d : BitVec 5) (v : BitVec 64) (r : Regs) :
    ExtraKept r (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v r) := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> exact extraKept_refl r

/-- An LDP pair write keeps the five registers. -/
theorem extraKept_pairRegs (Rt Rt2 : BitVec 5)
    (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)) (r : Regs) :
    ExtraKept r (pairRegs Rt Rt2 v r) := by
  have hs : ∀ q : Regs, ExtraKept q (IsaWitness.Forms.Impl.LdstKit.speGPR q) :=
    fun q => extraKept_refl q
  unfold pairRegs
  dsimp only
  split
  · exact extraKept_trans (extraKept_trans (extraKept_writeX64 _ _ _) (extraKept_writeX64 _ _ _))
      (hs _)
  · exact extraKept_trans (extraKept_writeX64 _ _ _) (extraKept_writeX64 _ _ _)

/-- The executing state `b` of a cycle from `a`: equal user projections (`FPCR`, TLS) and equal
`PSTATE` (`reach_regs`) give the five registers. -/
theorem extraKept_of_prefix {a b : State} (hp : projRegs b = projRegs a)
    (hP : b.regs.PSTATE = a.regs.PSTATE) : ExtraKept a.regs b.regs :=
  ⟨congrArg UserRegs.fpControl hp, by rw [hP], by rw [hP], congrArg UserRegs.tlsRW hp,
    congrArg UserRegs.tlsRO hp⟩

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- `regForm_gprR`'s step keeps the five registers when its write `Wr` does. -/
theorem regForm_extraR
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
    (f : Form) (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks sites : List Nat) (Wr : Regs → Regs) (fp : Footprint)
    (x : D.Fields) (hx : D.encode x = w)
    (hprog : ∀ c ∈ D.cases, RegShape see ks sites Wr fp (c.prog real x))
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false)
    (hWx : ∀ r : Regs, ExtraKept r (Wr r))
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ExtraKept s.regs t.regs := by
  obtain ⟨sExec, sMid, ⟨_, _, hre⟩, hp, hm, -, -, ha⟩ :=
    regForm_instr I hI hCL hS4 hP hClean hDraws H hcyc
    w hfw f D hdata hcf see ks sites Wr fp x hx hprog hbti InstrFrame.endFp hend
  have hE := extraKept_of_endAgree (fun l hl => ha l hl)
  rw [hm] at hE
  exact extraKept_trans (extraKept_of_prefix hp (reach_regs hS4 H hre).2.2)
    (extraKept_trans (extraKept_see see _) (extraKept_trans (hWx _) hE))

/-- `regForm_gprR`'s step keeps `UserKeptV1` when its write `Wr` does (`regForm_userR` and
`regForm_extraR`). -/
theorem regForm_userV1R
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
    (hWu1 : ∀ r : Regs, UserKeptV1 r (Wr r))
    (hend : ∀ (sX sExec sMid : State) (dd : DecodedForm inv) (cs : Case dd.witness.spec.Fields),
      ExecForm real inv w sX sExec dd cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real dd.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs :=
  ⟨regForm_userR I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw f D hdata hcf see ks sites Wr fp
      x hx hprog hbti (fun r => (hWu1 r).1) hend,
    regForm_extraR I hI hCL hS4 hP hClean hDraws H hcyc w hfw f D hdata hcf see ks sites Wr fp
      x hx hprog hbti (fun r => (hWu1 r).2) hend⟩

/-- `ldp_gpr`'s step keeps the five registers. -/
theorem ldp_extraR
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
    ExtraKept s.regs t.regs := by
  obtain ⟨sExec, st, t1, v, hp, est, -, ⟨hPv, -, hPs, -⟩, -, -, ha⟩ :=
    ldp_step I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hRn hpure
      (fun v st t => PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn st.regs
          + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x)
              (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t ∧
        IsaWitness.Forms.Impl.LdstKit.bigEnd st.regs = false ∧ st.regs.PSTATE = s.regs.PSTATE ∧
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
        obtain ⟨_, _, hre⟩ := hr
        exact ⟨v, t, hrun, hpost, by rw [e]; exact hbe, by rw [e]; exact (reach_regs hS4 H hre).2.2,
          hbind st t v e m (hva ▸ hpost)⟩)
      (fun v st t hpost => by rw [hpost.1.1]; exact ⟨rfl, rfl, rfl⟩)
      InstrFrame.endFp hend
  have hE := extraKept_of_endAgree (fun l hl => ha l hl)
  have h1 : ExtraKept sExec.regs t1.regs := by
    rw [hPv.1, est]; exact extraKept_see _ _
  have hPx : sExec.regs.PSTATE = s.regs.PSTATE := by rw [est] at hPs; exact hPs
  exact extraKept_trans (extraKept_of_prefix hp hPx)
    (extraKept_trans h1 (extraKept_trans (extraKept_pairRegs _ _ _ _) hE))

/-- `ldp_gpr`'s step keeps `UserKeptV1` (`ldp_userR` and `ldp_extraR`). -/
theorem ldp_userV1R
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
    UserKeptV1 s.regs t.regs :=
  ⟨ldp_userR I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hRn hpure _hRt
      _hRt2 lo hi hreach hend,
    ldp_extraR I hI hCL hS4 hP hClean hDraws H hcyc hs0 w hfw hcf x hx hsf hne hRn hpure _hRt
      _hRt2 lo hi hreach hend⟩

open IsaWitness.Forms.Impl IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
  IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv in
/-- `ret_gpr_K`'s step keeps the five registers: the branch-type writes and `retWrite` touch none
of them, and profiling's quiet calls write only `CycleAmbient` (`extraKept_of_ambient`). -/
theorem ret_extra_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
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
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.Branch.RET.form)
    (x : Forms.Branch.RET.Fields) (hx : Forms.Branch.RET.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs →
        btiFault s' = false)
    (_h30 : x.Rn = 30#5) (_hlow : (s.regs.gpr[30]).toNat < 2 ^ 55)
    (_hs0 : s.regs.PSTATE.EL = 0#2)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    ExtraKept s.regs t.regs := by
  obtain ⟨_, hout, hnexc, hfin⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch hexec hmid hendp _ =>
    have hw : w' = w := hfw w' sFetch hfetch
    subst hw
    have hreach0 := hexec
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hproj : projRegs sExec = projRegs s :=
      CertiFFI.Card.Execution.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon _ Forms.Branch.RET.data rfl w' hcf x hx
        (BtiShape Forms.Branch.RET.form.seeIndex [4009]
            (IsaWitness.Forms.Impl.Forms.Branch.Return.program x.Rn))
        (btiCases_shapeG Forms.Branch.RET.exec Forms.Branch.RET.form.seeIndex [4009] x _ rfl real)
            d' hd' c' hc'
    have hb0 := hbti sX hreach0
    obtain ⟨-, -, eu, -, -⟩ := site_mem Forms.Branch.RET.form.seeIndex H hre
    have hSR : StepReady
        { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs } := eu.1.1.1.1
    have hFr : ExecFrame (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) := eu.1.1.2.1
    have hgcs0 : featureAt (Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs) .FEAT_GCS =
        false := CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsOff
      (s := { sX with regs := Register.SEE.set Forms.Branch.RET.form.seeIndex sX.regs })
      (CertiFFI.Card.Rules.Release.Export.ExcCallOk.excCtx_of hSR.off hSR.user hFr)
    have hWK := IsaWitness.Export.RetWriteKeep.stepReady_ret sX Forms.Branch.RET.form.seeIndex
      (IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) hre H.memCfg).1.1
    have runK : ∀ (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases),
        ∃ t1, (c'.prog real d'.fields).run sX = .ok () t1 ∧ ExtraKept sX.regs t1.regs := by
      intro d' hd' c' hc'
      obtain ⟨s', hrun, e', m'⟩ := btiShape_run _ _ _ _ (hshape d' hd' c' hc') sX hb0
      have hgcs : IsaWitness.Forms.Impl.Forms.Branch.gcsPushAt s'.regs = false := by
        rw [e']; exact CertiFFI.Card.Rules.Release.Export.ExcCallOk.gcsPushAtOff hgcs0
      obtain ⟨t1, hok, u', ⟨-, uk, -⟩, ht, -⟩ := ret_prog_run_K x.Rn s' hgcs
        (fun st => StepReady st ∧ ExtraKept sX.regs st.regs ∧ st.mem = sX.mem)
        (fun st h1 h2 => ⟨IsaWitness.Std.UserView.CycleReads.stepReady_same_regs
          (s := { sX with regs := retRegs (Register.SEE.set Forms.Branch.RET.form.seeIndex
            sX.regs) }) (by rw [h1, e']) hWK,
          by rw [h1, e']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, h2.trans m'⟩)
        (fun st op ⟨hs, hk, hmm⟩ => by
          obtain ⟨t2, run, mem, tags, ev, -, rest⟩ :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.profileOff st op hs.off hs.user
          have dbg :=
            IsaWitness.ModelIface.Arch.S3ProfileOff.Facts.call_profile_readinessDebug_of_off
              hs.off op run
          exact ⟨t2, run, IsaWitness.Std.UserView.CycleExecuteFrames.stepReady_of_quiet hs mem
            tags ev rest dbg, extraKept_trans hk (extraKept_of_ambient rest), mem.trans hmm⟩)
      refine ⟨t1, hrun.trans hok, ?_⟩
      rw [ht]
      exact extraKept_trans uk ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hcs, _, harm⟩ := hform
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨t1, hok, uk⟩ := runK d hd cs hcs
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact extraKept_trans (extraKept_of_prefix hproj (reach_regs hS4 H hre).2.2)
        (extraKept_trans uk (extraKept_of_endAgree (fun l hl => hend' hok l hl)))
    · obtain ⟨_, hok, _⟩ := runK d0 hd0 c0' hc0'
      rw [hok] at herr
      cases herr

open IsaWitness.Forms.Impl IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
  IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv in
/-- `ret_gpr_K`'s step keeps `UserKeptV1` (`ret_user_K` and `ret_extra_K`). -/
theorem ret_userV1_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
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
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Forms.Branch.RET.form)
    (x : Forms.Branch.RET.Fields) (hx : Forms.Branch.RET.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Forms.Branch.RET.form.seeIndex s0.regs →
        btiFault s' = false)
    (_h30 : x.Rn = 30#5) (_hlow : (s.regs.gpr[30]).toNat < 2 ^ 55)
    (hs0 : s.regs.PSTATE.EL = 0#2)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    UserKeptV1 s.regs t.regs :=
  ⟨ret_user_K I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hbti _h30 _hlow hs0 hend,
    ret_extra_K I hI hCL hS4 hP hClean hDraws H hcyc w hfw hcf x hx hbti _h30 _hlow hs0 hend⟩

end CertiFFI.Card.Rules.Release.Export.SvebM1b
