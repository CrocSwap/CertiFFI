/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLoadU

/-!
# `Release.Export.KitStoreU`: unsigned-offset single stores, one instruction (Doug D1999; kit L3)

Every form whose cases are `BtiStep.cases E see ks` with `E.prog x = storeUProg dsz Rn Rt off`
(STR X/W, STRB, STRH, unsigned offset; `ModelIface/Decode/FormsStep/LoadStoreSingleKit`), with
base `Rn ≠ SP`: after the decode prefix (`SEE`, the site bumps) and the branch-target check, ONE
write of `dbytes dsz` bytes at `X[Rn] + off` through `accGPR0 STORE`, of the value
`storeData dsz Rt` (`Rt = 31` stores zeros), then the SPE tail (`storeRegs`). As
`KitLoad.loadU_instr` (whose prefix lemmas this reuses), generic in the form: the write call's
outcome and the state relation `P` are hypotheses (`hreach`), stated at every reachable
pre-execute state. The planned-write discharge of `hreach` is a separate lemma.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLoad
set_option autoImplicit false
variable {F : Type}

/-- The registers after the SPE tail, from the post-write registers `r`. -/
def storeRegs (r : Regs) : Regs :=
  if Register.SPESampleInFlight.get r then IsaWitness.Forms.Impl.LdstKit.speGPR r else r

/-- The store's write call at registers `r` (base `X[Rn]`, access descriptor from `Dc`). -/
def storeCall (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64) (Dc : AccessDescriptor)
    (r : Regs) : Call Unit :=
  Call.mem (Mem.Call.write (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn r + off)
    (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
    (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true Dc r)
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt r)))

/-- **`storeUProg` run** (base `Rn ≠ SP`): the one write, then the SPE tail. -/
theorem storeU_run (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hRn : Rn.toNat ≠ 31) (s : State)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ t, (storeCall dsz Rn Rt off Dc s.regs).run st = .ok () t ∧ P st t) :
    ∃ st t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      (IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off).run s = .ok () t ∧
      t.mem = t1.mem ∧ t.regs = storeRegs t1.regs := by
  obtain ⟨s1, h1, r1, m1⟩ := run_bump 4463 s
  obtain ⟨s2, h2, r2, m2⟩ := run_bump 4464 s1
  obtain ⟨D, s3, h3, r3, m3⟩ := run_choose 769 _ hpure s2
  obtain ⟨s4, h4, r4, m4⟩ := run_skip IsaWitness.Forms.Impl.Mem.accSites s3
  have e4 : s4.regs = s.regs := by rw [r4, r3, r2, r1]
  have f4 : s4.mem = s.mem := by rw [m4, m3, m2, m1]
  obtain ⟨t1, hc, hP⟩ := hcall s4 D e4 f4
  refine ⟨s4, t1, { t1 with regs := storeRegs t1.regs }, e4, f4, hP, ?_, rfl, rfl⟩
  have ht : (Rn.toNat != 31) = true := by simpa using hRn
  unfold IsaWitness.Forms.Impl.LdstKit.storeUProg
  rw [h1, h2, ht]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek]
  unfold IsaWitness.Forms.Impl.LdstKit.baseProg
  rw [ite_eq_right_of_eq_false _ _ (eq_false hRn), run_peek, run_peek]
  rw [run_call _ _ _ () t1 (by rw [e4]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.speTail
  rw [run_test]
  split
  · rename_i hs
    rw [run_setRegs]
    simp only [storeRegs] at hs ⊢
    simp only [hs, ↓reduceIte]
    rfl
  · rename_i hs
    simp only [storeRegs] at hs ⊢
    simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **`storeU` case run.** A case program runs as `storeU_run` from the post-prefix state. -/
theorem storeU_case_run (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int)
    (ks : List Nat) (x : F) (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hRn : Rn.toNat ≠ 31) (p : Prog) (hp : BtiCaseProg E see ks x p) (s : State)
    (hbti : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hcall : ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s.regs → st.mem = s.mem →
      ∃ t, (storeCall dsz Rn Rt off Dc (Register.SEE.set see s.regs)).run st = .ok () t ∧
        P st t) :
    ∃ st t1 t, st.regs = Register.SEE.set see s.regs ∧ st.mem = s.mem ∧ P st t1 ∧
      p.run s = .ok () t ∧ t.mem = t1.mem ∧ t.regs = storeRegs t1.regs := by
  let s' : State := { s with regs := Register.SEE.set see s.regs }
  obtain ⟨sb, hb, rb, mb⟩ := bumps_run ks s'
  have rb' : sb.regs = Register.SEE.set see s.regs := rb
  have hrun : p.run s = (E.prog x).run sb := by
    rcases hp with rfl | rfl
    · unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
      rw [run_setRegs]
      exact hb _
    · unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix
      rw [run_setRegs]
      refine (hb _).trans ?_
      have hf : btiFault sb = false := by
        unfold btiFault at hbti ⊢
        rw [rb]
        exact hbti
      rw [run_test, hf]
      rfl
  obtain ⟨st, t1, t, est, mst, hP, ht, hm, hr⟩ :=
    storeU_run dsz Rn Rt off hRn sb hpure P (fun st Dc e m => by
      rw [rb']
      exact hcall st Dc (e.trans rb') (m.trans mb))
  refine ⟨st, t1, t, est.trans rb', mst.trans mb, hP, ?_, hm, hr⟩
  rw [hrun, hE]
  exact ht

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **L3 `storeU_instr`**: an `.instr` cycle of ANY form whose cases are `BtiStep.cases E see ks`
with `E.prog x = storeUProg dsz Rn Rt off` (STR x/w, STRH, STRB, unsigned offset), base
`Rn ≠ SP`: ONE write of `dbytes dsz` bytes of `storeData dsz Rt` at `X[Rn] + off`. -/
theorem storeU_instr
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
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : State → State → Prop)
    (hreach : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        ∃ t, (storeCall dsz Rn Rt off Dc (Register.SEE.set see s0.regs)).run st = .ok () t ∧
          P st t)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧ P st t1 ∧
      sMid.mem = t1.mem ∧ sMid.regs = storeRegs t1.regs ∧
      EndOfInstructionPost sMid t ∧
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
      CertiFFI.Card.Execution.Proof.projRegs_of_execForm hCL hS4 hP hClean hDraws H hre hform
    have hend' := hend sX sExec sMid d cs hform hreach0
    obtain ⟨hcs, _, harm⟩ := hform
    have hshape := fun (d' : DecodedForm inv) (hd' : classify inv w' = some d')
        (c' : Case d'.witness.spec.Fields) (hc' : c' ∈ d'.witness.spec.cases) =>
      case_transfer I hI (real := real) H.invCanon f D hdata w' hcf x hx
        (BtiCaseProg E see ks x) (hc ▸ btiCaseProg_cases E see ks real x) d' hd' c' hc'
    obtain ⟨hb0, hc0⟩ := hreach sX hreach0
    rcases harm with ⟨hd, rfl⟩ | ⟨d0, c0', e, hd0, hc0', _, herr, _⟩
    · obtain ⟨st, t1, t0, est, mst, hPv, hok, hm, hr⟩ :=
        storeU_case_run E see ks x dsz Rn Rt off hE hRn _ (hshape d hd cs hcs) sExec hb0
          hpure P hc0
      have hmid' : (cs.prog real d.fields).run sExec = .ok () sMid := by
        rcases hmid with h | ⟨h, _⟩
        · exact h
        · rw [hok] at h; cases h
      rw [hok] at hmid'
      cases hmid'
      exact ⟨sExec, st, t1, _, hreach0, hproj, est, mst, hPv, hm, hr, hendp, hend' hok⟩
    · obtain ⟨_, _, _, _, _, _, hok, _, _⟩ :=
        storeU_case_run E see ks x dsz Rn Rt off hE hRn _ (hshape d0 hd0 c0' hc0') sX hb0
          hpure P hc0
      rw [hok] at herr
      cases herr

end CertiFFI.Card.Rules.Release.Export.KitStore
end
