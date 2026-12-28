/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SynStpOffW
public import CertiFFI.Card.Rules.Release.Export.KitStpW
open IsaWitness.Release.Export.SvebM1b (kit_hend_of)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfGpr
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitMem IsaWitness.Release.Export.KitStore
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false

theorem half_gpr : ∀ {real : Type} [SailReal real] [SailReal.Laws real],
  IsaWitness.ModelIface.Step.StepFacts ∧
  IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts ∧
  IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts ∧
  ∃ (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop)
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    (_ : IsaWitness.Forms.Export.Inventory.MissingSysValid Q V)
    (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧
    IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
    IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
    ∃ (inv : InventoryWitnesses) (s t : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
    IsaWitness.Std.ArchFacts.CfgAtControlLocal ∧ IsaWitness.Std.Cycle.s4_fetchInstr_stmt ∧
    PrimNoSee ∧ CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI) ∧
    (∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
      ∧
    S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc ∧
    InstrCycle real inv s t ∧
    s.regs.PSTATE.EL = 0#2 ∧
    ∃ w : BitVec 32,
    (∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w) ∧
    classifyForm w = some Forms.LoadStore.StpOffset.form ∧
    ∃ x : Forms.LoadStore.StpOffset.Fields, Forms.LoadStore.StpOffset.encode x = w ∧
    x.sf = 1#1 ∧ Forms.LoadStore.StpOffset.ovST x = false ∧
    (Undef.model ModelGen.AccessDescriptor).Pure ∧
    (∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)
          } = false ∧
      (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
          Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set
      Forms.LoadStore.StpOffset.form.seeIndex
          s0.regs) = false ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs →
        st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st
          (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false
            (Forms.LoadStore.StpOffset.tc x) D st.regs)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
        isAligned (baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true) ∧
    ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  intro real sr laws
  obtain ⟨Q, V, I, hI, ms, arch, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14,
      f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _, _, step,
    inv, words, Site, cl, s4, pn, clean, draws, igp, store, k, x, s, t, cf, enc, sf, ov, sl,
    ready, cyc⟩ := SynStpOffW.w_stpOffStep (real := real)
  obtain ⟨c, acc, H, cs, wr, rs, hf, hel, site, -⟩ := ready
  have hend := kit_hend_of (w := words k) H cs wr rs cyc.1
  refine ⟨step, f8, igp, store, Q, V, I, hI, ms, arch, f0, f1, f2, f3, f4, f5, f6, f7, f9, f10,
      f11, f12, f13, f14, f15, f16, f17, f18, f19, f20,
    inv, seeReset s, t, c, acc, cl, s4, pn, clean, draws, H, cyc, hel, words k, hf, cf, x, enc, sf,
      ov,
    DrawsPure.pure_AccessDescriptor, ?_, hend⟩
  intro s0 reach
  obtain ⟨bt, sp, lse, be, rw⟩ := sl _ site s0 reach
  refine ⟨bt, sp, lse, be, ?_⟩
  intro st D hr hm
  obtain ⟨r, al, -⟩ := rw st D hr hm
  exact ⟨r, al⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HalfGpr
