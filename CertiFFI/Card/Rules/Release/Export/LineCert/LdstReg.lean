/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.KitLdpPostFacts
public import CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode
public import IsaWitness.Release.Export.SvebD2Arms
public import IsaWitness.Release.Export.DrawsPure
public import IsaWitness.Release.Export.CardMemArm
public import IsaWitness.Release.Export.KitStoreUGpr
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUB
import IsaWitness.Release.Export.UserSveReached

/-! Single-register loads and stores. The classified case fixes the program, including
the extension and scaling of the index. A site supplies the resulting displacement
on all reachable execution states, so the existing byte-view bindings apply unchanged. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal_see)
open IsaWitness.Release.Export.SvebM1b (case_transfer gpr_of_endAgree gpr_of_projRegs kit_hend_of run_call speGPR_frame writeX64_frame)
open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Release.Export.KitLoad (bumps_run)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost run_bump run_choose run_peek run_setRegs run_skip run_test)
@[expose] public noncomputable section
open IsaWitness.Release.Export.CardCycle
open IsaWitness.Release.Export.CardMemArm
open IsaWitness.Release.Export.KitL1
open IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Release.Export.KitLoad
open IsaWitness.Release.Export.KitStore
open CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std.Mem.Store

namespace CertiFFI.Card.Rules.Release.Export.KitLoadW
open IsaWitness.Forms.Impl.LdstKit (speGPR loadProg loadVal dbytes spBad)
open IsaWitness.Release.Export.KitLdpPost (baseVal run_baseProg)
open IsaWitness.Forms.Impl
set_option autoImplicit false

private theorem loadW_run (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (post wb tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (readAddr post (baseVal Rn s.regs) off) (dbytes dsz)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc Dc s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (loadProg l1 l2 dsz regsz sg Rn Rt off post wb false tc).run s = .ok () t ∧
      t.mem = t1.mem ∧
      t.regs = loadWRegs Rt Rn wb (baseVal Rn s.regs + off)
        (loadVal dsz regsz sg (Sail.BitVec.castWidth v)) t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump l1 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump l2 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨s5, h5, r5, m5⟩ := run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  have e5 : s5.regs = s.regs := r5.trans e4
  have f5 : s5.mem = s.mem := m5.trans f4
  obtain ⟨v, t1, hc, hP⟩ := hcall s5 D e5 f5
  refine ⟨s5, v, t1, { t1 with regs := (loadWRegs Rt Rn wb (baseVal Rn s.regs + off)
    (loadVal dsz regsz sg (Sail.BitVec.castWidth v)) t1.regs) }, e5, f5, hP, ?_, rfl, rfl⟩
  unfold IsaWitness.Forms.Impl.LdstKit.loadProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek, h5]
  have hbv : baseVal Rn s4.regs = baseVal Rn s.regs := by rw [e4]
  rw [hbv, run_call _ _ _ v t1 (by
    have := hc; rw [e4]; simpa [readAddr, e5] using this)]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_setRegs]
  cases wb
  · simp only [Bool.false_eq_true, ite_false]
    rw [run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [loadWRegs, Bool.false_eq_true, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [loadWRegs, Bool.false_eq_true, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · simp only [ite_true, Bool.false_eq_true, ite_false]
    unfold IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.setX
    by_cases hR : Rn.toNat = 31
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
      unfold IsaWitness.Forms.Impl.LdstKit.setSP
      rw [run_setRegs, run_test]
      split
      · rename_i hs
        rw [run_setRegs]
        simp only [loadWRegs, hR, ite_true] at hs ⊢
        simp only [hs, ↓reduceIte]
        rfl
      · rename_i hs
        simp only [loadWRegs, hR, ite_true] at hs ⊢
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
      rw [run_setRegs, run_test]
      split
      · rename_i hs
        rw [run_setRegs]
        simp only [loadWRegs, hR, ite_true, ite_false] at hs ⊢
        simp only [hs, ↓reduceIte]
        rfl
      · rename_i hs
        simp only [loadWRegs, hR, ite_true, ite_false] at hs ⊢
        simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rfl

private theorem wx_gpr (d : BitVec 5) (y : BitVec 64) (q : Regs) (hd : d.toNat ≠ 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).gpr =
      q.gpr.setIfInBounds d.toNat y := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  simp [hd]

private theorem wx_sp (d : BitVec 5) (y : BitVec 64) (q : Regs) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d y q).SP_EL0 = q.SP_EL0 := by
  unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
  split <;> rfl

/-- `loadWRegs` keeps the PC, `__BranchTaken` and `PSTATE`. -/
private theorem loadWRegs_frame (Rt Rn : BitVec 5) (wb : Bool) (a v : BitVec 64) (r : Regs) :
    (loadWRegs Rt Rn wb a v r)._PC = r._PC ∧
      Register.__BranchTaken.get (loadWRegs Rt Rn wb a v r) = Register.__BranchTaken.get r ∧
      (loadWRegs Rt Rn wb a v r).PSTATE = r.PSTATE := by
  obtain ⟨p, q, e⟩ := writeX64_frame Rt v r
  have h3 : ∀ r3 : Regs, r3._PC = r._PC → Register.__BranchTaken.get r3 =
      Register.__BranchTaken.get r → r3.PSTATE = r.PSTATE →
      (if Register.SPESampleInFlight.get r3 then speGPR r3 else r3)._PC = r._PC ∧
      Register.__BranchTaken.get (if Register.SPESampleInFlight.get r3 then speGPR r3 else r3) =
        Register.__BranchTaken.get r ∧
      (if Register.SPESampleInFlight.get r3 then speGPR r3 else r3).PSTATE = r.PSTATE := by
    intro r3 a3 b3 c3
    split
    · obtain ⟨p', q', e'⟩ := speGPR_frame r3
      exact ⟨p'.trans a3, q'.trans b3, e'.trans c3⟩
    · exact ⟨a3, b3, c3⟩
  unfold loadWRegs
  dsimp only
  apply h3
  all_goals
    split
    · split
      · exact by assumption
      · first
        | exact (writeX64_frame Rn a _).1.trans p
        | exact (writeX64_frame Rn a _).2.1.trans q
        | exact (writeX64_frame Rn a _).2.2.trans e
    · first | exact p | exact q | exact e

/-- `loadWRegs` at a real register `Rt` sets `loadWGpr`. -/
private theorem loadWRegs_gpr (Rt Rn : BitVec 5) (wb : Bool) (a v : BitVec 64) (r : Regs)
    (hRt : Rt.toNat ≠ 31) : (loadWRegs Rt Rn wb a v r).gpr = loadWGpr Rt Rn wb a v r.gpr := by
  have hs : ∀ q : Regs, (speGPR q).gpr = q.gpr := fun _ => rfl
  unfold loadWRegs loadWGpr
  dsimp only
  by_cases hR : Rn.toNat = 31
  · cases wb <;> simp only [hR, ite_true, Bool.false_eq_true, ite_false, and_false,
      ne_eq, not_true_eq_false] <;> split <;> simp only [hs, wx_gpr _ _ _ hRt]
  · cases wb <;> simp only [hR, ite_true, Bool.false_eq_true, ite_false, and_true,
      ne_eq, not_false_eq_true] <;> split <;>
      simp only [hs, wx_gpr _ _ _ hRt, wx_gpr _ _ _ hR]

/-- `loadWRegs`' `SP_EL0`: the writeback for `wb` and `Rn = 31`, else unchanged. -/
private theorem loadWRegs_sp (Rt Rn : BitVec 5) (wb : Bool) (a v : BitVec 64) (r : Regs) :
    (loadWRegs Rt Rn wb a v r).SP_EL0 = if wb = true ∧ Rn.toNat = 31 then a else r.SP_EL0 := by
  have hs : ∀ q : Regs, (speGPR q).SP_EL0 = q.SP_EL0 := fun _ => rfl
  unfold loadWRegs
  dsimp only
  by_cases hR : Rn.toNat = 31
  · cases wb <;> simp only [hR, ite_true, Bool.false_eq_true, ite_false, and_true] <;>
      split <;> simp only [hs, wx_sp]
  · cases wb <;> simp only [hR, ite_false, Bool.false_eq_true, and_false, ite_true] <;>
      split <;> simp only [hs, wx_sp]

end CertiFFI.Card.Rules.Release.Export.KitLoadW

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.KitLdpPost (baseVal_see)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
open IsaWitness.Forms.Impl.LdstKit (loadProg storeProg dbytes)
open IsaWitness.Forms.Impl.Forms.AddSubExtend (regValue extendSites)
open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64)

open CertiFFI.Card.Rules.Release.Export.KitLoadW
open IsaWitness.Release.Export.KitLoad (bumps_run)
open IsaWitness.Forms.Impl.LdstKit (spBad speGPR setX wbTail speTail setBase setSP)

private theorem runPrefix (see : Int) (ks : List Nat) (q p : Prog) (hp : SingleCase see ks q p)
    (s : State) (hb : btiFault { s with regs := Register.SEE.set see s.regs } = false) :
    ∃ t, t.regs = Register.SEE.set see s.regs ∧ t.mem = s.mem ∧ p.run s = q.run t := by
  obtain ⟨b, rfl⟩ := hp
  obtain ⟨t, ht, hr, hm⟩ := IsaWitness.Release.Export.KitLoad.bumps_run ks { s with regs := Register.SEE.set see s.regs }
  refine ⟨t, hr, hm, ?_⟩
  unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
  rw [run_setRegs]
  refine (ht _).trans ?_
  cases b
  · rfl
  · have hf : btiFault t = false := by unfold btiFault at *; rw [hr]; exact hb
    show (Prog.test btiFault _ _).run t = _
    rw [run_test, hf]
    rfl

private def Result (s t : State) (g : Vector (BitVec 64) 31) (sp : BitVec 64) : Prop :=
  t.regs._PC = s.regs._PC ∧
  Register.__BranchTaken.get t.regs = Register.__BranchTaken.get s.regs ∧
  t.regs.PSTATE = s.regs.PSTATE ∧ t.regs.gpr = g ∧ t.regs.SP_EL0 = sp

private theorem beginRun (m : SingleMode) (see : Int) (ks : List Nat) (off : BitVec 64)
    (body : BitVec 64 → Prog) (p : Prog) (hp : SingleCase see ks (m.start body) p)
    (s : State) (hb : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (ho : m.offset (Register.SEE.set see s.regs) = off) :
    ∃ t, t.regs = Register.SEE.set see s.regs ∧ t.mem = s.mem ∧ p.run s = (body off).run t := by
  obtain ⟨u, hu, hmu, hr⟩ := runPrefix _ _ _ _ hp s hb
  subst off
  rw [← hu, hr]
  cases m with
  | reg rm ext sh =>
    obtain ⟨t, ht, et, mt⟩ := _root_.IsaWitness.Release.Export.KitLoad.bumps_run extendSites u
    refine ⟨t, et, mt.trans hmu, ?_⟩
    simp only [SingleMode.start, run_peek]
    exact ht _
  | _ => exact ⟨u, rfl, hmu, rfl⟩

private theorem addr (m : SingleMode) (a off : BitVec 64) :
    readAddr m.post a off = a + m.delta off := by
  unfold readAddr SingleMode.delta
  cases m.post <;> simp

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

private theorem loadRun (m : SingleMode) (see : Int) (ks : List Nat) (dsz regsz : Nat)
    (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64) (hRt : Rt.toNat ≠ 31)
    {w : BitVec 32} {u : State} (ho : offsetAt m w see off u)
    (hs : siteLoadSingle m w see dsz Rn off u)
    (s : State) (hr : ∃ sF drawn, ReachExec u sF s drawn w)
    (p : Prog) (hp : SingleCase see ks (loadSingleProg m dsz regsz sg Rn Rt) p) :
    ∃ t v, p.run s = .ok () t ∧
      Result s t (loadWGpr Rt Rn m.wb (baseVal Rn s.regs + off) v s.regs.gpr)
        (if m.wb = true ∧ Rn.toNat = 31 then baseVal Rn s.regs + off else s.regs.SP_EL0) ∧
      ∀ val, loadBindsB w see dsz regsz sg Rn (m.delta off) val u → v = val := by
  obtain ⟨hb, hsp, hc⟩ := hs s hr
  unfold loadSingleProg at hp
  obtain ⟨a, ea, ma, ha⟩ := beginRun _ _ _ _ _ _ hp s hb (ho s hr)
  obtain ⟨st, v, t1, t, est, mst, hv, hok, _, ht⟩ :=
    loadW_run m.first (m.first + 1) dsz regsz sg Rn Rt off m.post m.wb (m.tc Rn) a
      (fun h => by rw [ea]; exact hsp h) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor
      (fun v st t => PlannedReadPost st (baseVal Rn s.regs + m.delta off) (dbytes dsz) v t)
      (fun st D e h => by
        rw [ea, baseVal_see, addr]
        exact IsaWitness.Release.Export.KitLoad.plannedReadU_run (hc st D (e.trans ea) (h.trans ma)))
  let y := IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v)
  refine ⟨t, y, ha.trans hok, ?_, fun val h => h s hr st t1 v (est.trans ea) (mst.trans ma) hv⟩
  rw [hv.1, est, ea, baseVal_see] at ht
  obtain ⟨h1, h2, h3⟩ := loadWRegs_frame Rt Rn m.wb (baseVal Rn s.regs + off) y
    (Register.SEE.set see s.regs)
  unfold Result
  rw [ht, loadWRegs_gpr _ _ _ _ _ _ hRt, loadWRegs_sp]
  exact ⟨h1, h2, h3, rfl, rfl⟩

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

omit hCL hS4 hP hClean hDraws in
private theorem execute {u : State} {w : BitVec 32} {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f) (x : D.Fields) (hx : D.encode x = w)
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (post : State → State → Prop) (shape : Prog → Prop)
    (hc : ∀ c ∈ D.cases, shape (c.prog real x))
    (run : ∀ s0, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      ∀ p, shape p → ∃ t, p.run s0 = .ok () t ∧ post s0 t)
    {sX sExec : State} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hr : ∃ sF drawn, ReachExec u sF sX drawn w)
    (hf : ExecForm real inv w sX sExec d cs) :
    sExec = sX ∧ ∃ t, (cs.prog real d.fields).run sExec = .ok () t ∧ post sExec t := by
  have go := fun (d' : DecodedForm inv) (hd : classify inv w = some d')
      (c : Case d'.witness.spec.Fields) (h : c ∈ d'.witness.spec.cases) =>
    run sX hr _ (case_transfer I hI (real := real) hcanon f D hdata w hcf x hx shape hc d' hd c h)
  obtain ⟨hcs, _, harm⟩ := hf
  rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0, _, hd0, hc0, _, herr, _⟩
  · exact ⟨rfl, go d hd cs hcs⟩
  · obtain ⟨_, hok, _⟩ := go d0 hd0 c0 hc0
    rw [hok] at herr
    cases herr

private theorem finish (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f) (x : D.Fields) (hx : D.encode x = words k)
    (shape : Prog → Prop) (hc : ∀ c ∈ D.cases, shape (c.prog real x))
    (s t : State) (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t)
    (g : Regs → Vector (BitVec 64) 31) (sp : Regs → BitVec 64)
    (congr : ∀ a b : Regs, a.gpr = b.gpr → a.SP_EL0 = b.SP_EL0 → g a = g b ∧ sp a = sp b)
    (run : ∀ u, Site k u → ∀ s0, (∃ sF drawn, ReachExec u sF s0 drawn (words k)) →
      ∀ p, shape p → ∃ y, p.run s0 = .ok () y ∧ Result s0 y (g s0.regs) (sp s0.regs)) :
    t.regs._PC = s.regs._PC + 4#64 ∧ t.regs.gpr = g s.regs ∧ t.regs.SP_EL0 = sp s.regs := by
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, hout, hnexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnexc cls)
  | instr w sFetch sX sExec sMid d cs hform hfetch hexec hmid he _ =>
    have hw := hf _ _ hfetch
    subst w
    have ha := hend sX sExec sMid d cs hform hexec
    obtain ⟨hes, y, hok, hpc, hbt, hps, hg, hsp⟩ :=
      execute I hI inv D hdata hcf x hx H.invCanon
        (fun a b => Result a b (g a.regs) (sp a.regs)) shape hc (run _ hsite) hexec hform
    have hm : (cs.prog real d.fields).run sExec = .ok () sMid := by
      rcases hmid with h | ⟨h, _⟩
      · exact h
      · rw [hok] at h; cases h
    rw [hok] at hm
    cases hm
    obtain ⟨sF, drawn, hre⟩ := hexec
    have hp := IsaWitness.Release.Export.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hspE : sExec.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := by
      simpa [projRegs] using congrArg UserRegs.sp hp
    obtain ⟨eg, es⟩ := congr sExec.regs s.regs (gpr_of_projRegs hp) hspE
    refine ⟨?_, (gpr_of_endAgree (ha hok)).trans (hg.trans eg),
      (IsaWitness.Release.Export.KitL1.kept_of_endAgree (ha hok)).1.trans (hsp.trans es)⟩
    have adv := he.pcAdvance
    rw [hbt, hpc] at adv
    have hbr := IsaWitness.Std.SveV1.reachedPc ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep,
      H.hnoReset, H.hnoIllegal, H.syncCfg, H.nonSecure, H.hdataBacked⟩ hre
    have hbt0 : Register.__BranchTaken.get sExec.regs = false := hes.symm ▸ hbr.2
    have eq : sExec.regs._PC = s.regs._PC := by rw [hes]; exact hbr.1
    rw [adv, hbt0, eq]
    rfl

omit hCL hS4 hP hClean hDraws in
private theorem sample (a : State) :
    ∃ t, speTail.run a = .ok () t ∧ Result a t a.regs.gpr a.regs.SP_EL0 := by
  have hsp : ∀ q : Regs, (speGPR q).SP_EL0 = q.SP_EL0 := fun _ => rfl
  have h : (IsaWitness.Release.Export.KitStore.storeRegs a.regs).SP_EL0 = a.regs.SP_EL0 := by
    unfold IsaWitness.Release.Export.KitStore.storeRegs
    split
    · exact hsp _
    · rfl
  obtain ⟨hp, hb, hs⟩ := IsaWitness.Release.Export.KitStore.storeRegs_frame a.regs
  refine ⟨{ a with regs := IsaWitness.Release.Export.KitStore.storeRegs a.regs }, ?_, hp, hb, hs, IsaWitness.Release.Export.KitStore.storeRegs_gpr _, h⟩
  unfold IsaWitness.Forms.Impl.LdstKit.speTail IsaWitness.Release.Export.KitStore.storeRegs
  rw [run_test]
  split
  · rename_i he
    rw [run_setRegs]
    rfl
  · rename_i he
    rfl

omit hCL hS4 hP hClean hDraws in
private theorem storeTail (m : SingleMode) (Rn : BitVec 5) (off : BitVec 64) (a : State) :
    ∃ t, (wbTail Rn m.wb false (baseVal Rn a.regs + off)).run a = .ok () t ∧
      Result a t (storeSingleGpr m Rn off a.regs) (singleSp m Rn off a.regs) := by
  unfold IsaWitness.Forms.Impl.LdstKit.wbTail storeSingleGpr singleSp
  by_cases hw : m.wb = true
  · simp only [hw, ite_true, Bool.false_eq_true, ite_false, true_and]
    unfold IsaWitness.Forms.Impl.LdstKit.setBase
    by_cases hn : Rn.toNat = 31
    · simp only [hn, ite_true, ne_eq, not_true_eq_false, ite_false]
      unfold IsaWitness.Forms.Impl.LdstKit.setSP
      rw [run_setRegs]
      exact sample _
    · simp only [hn, ite_false, ne_eq, not_false_eq_true, ite_true]
      unfold IsaWitness.Forms.Impl.LdstKit.setX
      rw [run_setRegs]
      let y := baseVal Rn a.regs + off
      obtain ⟨t, ht, hp, hb, hs, hg, hsp⟩ :=
        sample { a with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn y a.regs }
      obtain ⟨p, b, s⟩ := writeX64_frame Rn y a.regs
      refine ⟨t, ht, hp.trans p, hb.trans b, hs.trans s, ?_, ?_⟩
      · simpa [IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64, hn, y] using hg
      · simpa [IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64, hn] using hsp
  · simp only [hw]
    exact sample a

omit hCL hS4 hP hClean hDraws in
private theorem storeRun (m : SingleMode) (see : Int) (ks : List Nat) (dsz : Nat)
    (Rn Rt : BitVec 5) (off : BitVec 64)
    {w : BitVec 32} {u : State} (ho : offsetAt m w see off u)
    (hs : siteStoreSingle m w see dsz Rn off u)
    (s : State) (hr : ∃ sF drawn, ReachExec u sF s drawn w)
    (p : Prog) (hp : SingleCase see ks (storeSingleProg m dsz Rn Rt) p) :
    ∃ t, p.run s = .ok () t ∧
      Result s t (storeSingleGpr m Rn off s.regs) (singleSp m Rn off s.regs) := by
  obtain ⟨hb, hsp, hc⟩ := hs s hr
  unfold storeSingleProg at hp
  obtain ⟨a, ea, ma, ha⟩ := beginRun _ _ _ _ _ _ hp s hb (ho s hr)
  obtain ⟨s1, h1, r1, m1⟩ := run_bump m.first a
  obtain ⟨s2, h2, r2, m2⟩ := run_bump (m.first + 1) s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = Register.SEE.set see s.regs := by rw [r4, r3, r2, r1, ea]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1, ma]
  obtain ⟨st, h5, r5, m5⟩ := IsaWitness.Release.Export.KitLdpPost.run_baseProg Rn s4 (fun h => by rw [e4]; exact hsp h)
  obtain ⟨hw, hal⟩ := hc st D (r5.trans e4) (m5.trans f4)
  obtain ⟨t1, ht, hpost⟩ := IsaWitness.Release.Export.KitStore.writeCall_post hw rfl rfl hal
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs))
  obtain ⟨t, hok, hp, hb, he, hg, hsp⟩ := storeTail m Rn off t1
  have er := hpost.1.trans (r5.trans e4)
  rw [er] at hp hb he hg hsp
  unfold storeSingleGpr at hg
  unfold singleSp at hsp
  rw [baseVal_see] at hg hsp
  refine ⟨t, ha.trans ?_, hp, hb, he, hg, hsp⟩
  unfold IsaWitness.Forms.Impl.LdstKit.storeProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg IsaWitness.Forms.Impl.LdstKit.storeDataProg
  simp only [h3, h4, run_peek, h5, Bool.false_eq_true, ite_false]
  rw [run_call _ _ _ () t1 (by
    rw [← r5]
    change (Call.mem (Mem.Call.write (readAddr m.post (baseVal Rn st.regs) off) _ _ _)).run st = _
    rw [addr]
    exact ht)]
  rw [hpost.1, r5] at hok
  exact hok

omit hCL hP hClean hDraws in
/-- Normal execution at a single-register load site. -/
theorem armLoadSingle
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (x : D.Fields) (hx : D.encode x = w)
    (m : SingleMode) (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hc : ∀ c ∈ D.cases, SingleCase see ks (loadSingleProg m dsz regsz sg Rn Rt) (c.prog real x))
    (_valid : m.valid Rn Rt) (hRt : Rt.toNat ≠ 31)
    (ho : offsetAt m w see off u) (hs : siteLoadSingle m w see dsz Rn off u) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  obtain ⟨hes, t, ht, he⟩ := execute I hI inv D hdata hcf x hx hcanon
    (fun a b => b.regs.PSTATE = a.regs.PSTATE) _ hc (fun a hr p hp => by
      obtain ⟨y, _, hy, ⟨_, _, he, _, _⟩, _⟩ :=
        loadRun m see ks dsz regsz sg Rn Rt off hRt ho hs a hr p hp
      exact ⟨y, hy, he⟩) ⟨sF, drawn, hre⟩ hform
  refine ⟨t, ht, ?_⟩
  rw [he, hes]
  exact IsaWitness.Release.Export.CardMemArm.reach_el0 hS4 H hre

/-- PC and register effects, including the modular base update for pre/post-index. -/
theorem loadSingleStep (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (see : Int) (ks : List Nat) (x : D.Fields) (hx : D.encode x = words k)
    (m : SingleMode) (dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hc : ∀ c ∈ D.cases, SingleCase see ks (loadSingleProg m dsz regsz sg Rn Rt) (c.prog real x))
    (_valid : m.valid Rn Rt) (hRt : Rt.toNat ≠ 31)
    (ho : ∀ u, Site k u → offsetAt m (words k) see off u)
    (hs : ∀ u, Site k u → siteLoadSingle m (words k) see dsz Rn off u)
    (val : BitVec 64)
    (hb : ∀ u, Site k u → loadBindsB (words k) see dsz regsz sg Rn (m.delta off) val u)
    (s t : State) (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧
    t.regs.gpr = loadWGpr Rt Rn m.wb (baseVal Rn s.regs + off) val s.regs.gpr ∧
    t.regs.SP_EL0 = singleSp m Rn off s.regs := by
  refine finish I hI inv words Site hCL hS4 hP hClean hDraws k D hdata hcf x hx _ hc s t hR hcyc
    (fun r => loadWGpr Rt Rn m.wb (baseVal Rn r + off) val r.gpr)
    (singleSp m Rn off) ?_ ?_
  · intro a b hg hsp
    unfold singleSp
    rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg hsp, hg, hsp]
    exact ⟨rfl, rfl⟩
  · intro u hu a hr p hp
    obtain ⟨y, v, hy, hres, hval⟩ :=
      loadRun m see ks dsz regsz sg Rn Rt off hRt (ho u hu) (hs u hu) a hr p hp
    rw [hval val (hb u hu)] at hres
    exact ⟨y, hy, hres⟩

omit hCL hP hClean hDraws in
/-- Normal execution at a single-register store site. -/
theorem armStoreSingle
    (hcanon : ∀ f W, inv f = some W → (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc)
    (w : BitVec 32) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (see : Int) (ks : List Nat) (x : D.Fields) (hx : D.encode x = w)
    (m : SingleMode) (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hc : ∀ c ∈ D.cases, SingleCase see ks (storeSingleProg m dsz Rn Rt) (c.prog real x))
    (_valid : m.valid Rn Rt)
    (ho : offsetAt m w see off u) (hs : siteStoreSingle m w see dsz Rn off u) :
    IsaWitness.Release.Export.CardCycle.FormRunOkAt real inv u w := by
  intro sF sX sExec drawn d cs hre hform
  obtain ⟨hes, t, ht, he⟩ := execute I hI inv D hdata hcf x hx hcanon
    (fun a b => b.regs.PSTATE = a.regs.PSTATE) _ hc (fun a hr p hp => by
      obtain ⟨y, hy, ⟨_, _, he, _, _⟩⟩ :=
        storeRun m see ks dsz Rn Rt off ho hs a hr p hp
      exact ⟨y, hy, he⟩) ⟨sF, drawn, hre⟩ hform
  refine ⟨t, ht, ?_⟩
  rw [he, hes]
  exact IsaWitness.Release.Export.CardMemArm.reach_el0 hS4 H hre

/-- PC and register effects, including the modular base update for pre/post-index. -/
theorem storeSingleStep (k : Nat) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (see : Int) (ks : List Nat) (x : D.Fields) (hx : D.encode x = words k)
    (m : SingleMode) (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hc : ∀ c ∈ D.cases, SingleCase see ks (storeSingleProg m dsz Rn Rt) (c.prog real x))
    (_valid : m.valid Rn Rt)
    (ho : ∀ u, Site k u → offsetAt m (words k) see off u)
    (hs : ∀ u, Site k u → siteStoreSingle m (words k) see dsz Rn off u)
    (s t : State) (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧
    t.regs.gpr = storeSingleGpr m Rn off s.regs ∧
    t.regs.SP_EL0 = singleSp m Rn off s.regs := by
  refine finish I hI inv words Site hCL hS4 hP hClean hDraws k D hdata hcf x hx _ hc s t hR hcyc
    (storeSingleGpr m Rn off)
    (singleSp m Rn off) ?_ ?_
  · intro a b hg hsp
    unfold singleSp storeSingleGpr
    rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg hsp, hg, hsp]
    exact ⟨rfl, rfl⟩
  · intro u hu a hr p hp
    exact storeRun m see ks dsz Rn Rt off (ho u hu) (hs u hu) a hr p hp
end CertiFFI.Card.Rules.Release.Export.LineCert
