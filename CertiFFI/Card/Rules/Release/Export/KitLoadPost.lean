/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpPost
public import CertiFFI.Card.Rules.Release.Export.KitLoadU

/-!
# `Release.Export.KitLoadPost`: single loads with base writeback, one instruction

Every form whose cases are the decode prefix, the optional branch-target
check and `LdstKit.loadProg l1 l2 dsz regsz sg Rn Rt off post true false tc`
(LDR, LDRB, LDRH, LDRS*, post-index and pre-index, with no writeback
overlap). After the prefix the program draws the access descriptor, reads
the base (`SP_EL0` for `Rn = 31`, after the SP alignment check, whose
fault is excluded by hypothesis), does ONE read of `dbytes dsz` bytes at
the base (post-index) or at base plus offset (pre-index), writes `Rt`,
writes the base back as base plus offset and runs the SPE tail. The read
call's outcome is a hypothesis, as in `KitLdpPost`. Only successful
execution is described.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.SvebM1b
namespace CertiFFI.Card.Rules.Release.Export.KitLoadPost
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitLdpPost (baseVal run_baseProg)
open CertiFFI.Card.Rules.Release.Export.KitLoad (bumps_run)
set_option autoImplicit false

/-- The registers after `Rt := val`, the base writeback to `a` and the SPE
tail, from the post-read registers `r`. -/
def wbRegs (Rt Rn : BitVec 5) (val a : BitVec 64) (r : Regs) : Regs :=
  let r2 := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rt val r
  let r3 := if Rn.toNat = 31 then { r2 with SP_EL0 := a }
    else IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 Rn a r2
  if Register.SPESampleInFlight.get r3 then IsaWitness.Forms.Impl.LdstKit.speGPR r3 else r3

/-- The accessed address: the base for post-index, else base plus offset. -/
def accessAt (post : Bool) (base off : BitVec 64) : BitVec 64 :=
  if post then base else base + off

/-- The load program with writeback and no unknown base. -/
def loadWbProg (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (post tc : Bool) : Prog :=
  IsaWitness.Forms.Impl.LdstKit.loadProg l1 l2 dsz regsz sg Rn Rt off post true false tc

theorem loadWb_run (l1 l2 dsz regsz : Nat) (sg : Bool) (Rn Rt : BitVec 5) (off : BitVec 64)
    (post tc : Bool) (s : State)
    (hsp : Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad s.regs = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor), st.regs = s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read (accessAt post (baseVal Rn s.regs) off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D s.regs))).run st =
          .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc).run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) (baseVal Rn s.regs + off) t1.regs := by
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
  refine ⟨s5, v, t1, { t1 with regs := wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz
    regsz sg (Sail.BitVec.castWidth v)) (baseVal Rn s.regs + off) t1.regs }, e5, f5, hP, ?_,
    rfl, rfl⟩
  unfold loadWbProg IsaWitness.Forms.Impl.LdstKit.loadProg
  rw [h1, h2]
  unfold IsaWitness.Forms.Impl.Mem.accGPRProg
  rw [h3, h4, run_peek, h5]
  have hbv : baseVal Rn s4.regs = baseVal Rn s.regs := by rw [e4]
  simp only [hbv]
  rw [run_call _ _ _ v t1 (by rw [e4]; exact hc)]
  unfold IsaWitness.Forms.Impl.LdstKit.setX IsaWitness.Forms.Impl.LdstKit.wbTail
    IsaWitness.Forms.Impl.LdstKit.setBase IsaWitness.Forms.Impl.LdstKit.speTail
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [run_setRegs]
  by_cases hR : Rn.toNat = 31
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setSP
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [wbRegs, hR, ite_true] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [wbRegs, hR, ite_true] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hR)]
    unfold IsaWitness.Forms.Impl.LdstKit.setX
    rw [run_setRegs, run_test]
    split
    · rename_i hs
      rw [run_setRegs]
      simp only [wbRegs, hR, ite_false] at hs ⊢
      simp only [hs, ↓reduceIte]
      rfl
    · rename_i hs
      simp only [wbRegs, hR, ite_false] at hs ⊢
      simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- A case program runs as `loadWb_run` from the post-prefix state, given
the branch-target check off there. -/
theorem loadWb_case_run (see : Int) (ks : List Nat) (l1 l2 dsz regsz : Nat) (sg : Bool)
    (Rn Rt : BitVec 5) (off : BitVec 64) (post tc : Bool) (p : Prog)
    (hp : ∃ b : Bool, p = IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
      (IsaWitness.Forms.Impl.EodCases.eodW b (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc)))
    (s : State)
    (hbti : btiFault { s with regs := Register.SEE.set see s.regs } = false)
    (hsp : Rn.toNat = 31 →
      IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s.regs) = false)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (P : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8) → State → State → Prop)
    (hcall : ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set see s.regs → st.mem = s.mem →
      ∃ v t, (Call.mem (Mem.Call.read
        (accessAt post (baseVal Rn (Register.SEE.set see s.regs)) off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tc D
          (Register.SEE.set see s.regs)))).run st = .ok v t ∧ P v st t) :
    ∃ st v t1 t, st.regs = Register.SEE.set see s.regs ∧ st.mem = s.mem ∧ P v st t1 ∧
      p.run s = .ok () t ∧ t.mem = t1.mem ∧
      t.regs = wbRegs Rt Rn (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg
        (Sail.BitVec.castWidth v)) (baseVal Rn (Register.SEE.set see s.regs) + off) t1.regs := by
  obtain ⟨b, rfl⟩ := hp
  let s' : State := { s with regs := Register.SEE.set see s.regs }
  obtain ⟨sb, hb, rb, mb⟩ := bumps_run ks s'
  have rb' : sb.regs = Register.SEE.set see s.regs := rb
  have hrun : (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks
      (IsaWitness.Forms.Impl.EodCases.eodW b
        (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc))).run s =
      (loadWbProg l1 l2 dsz regsz sg Rn Rt off post tc).run sb := by
    unfold IsaWitness.Forms.Impl.BtiStep.decodePrefix IsaWitness.Forms.Impl.EodCases.eodW
    rw [run_setRegs]
    refine (hb _).trans ?_
    cases b
    · rfl
    · have hf : btiFault sb = false := by
        unfold btiFault at hbti ⊢
        rw [rb]
        exact hbti
      show (Prog.test btiFault _ _).run sb = _
      rw [run_test, hf]
      rfl
  obtain ⟨st, v, t1, t, est, mst, hP, ht, hm, hr⟩ :=
    loadWb_run l1 l2 dsz regsz sg Rn Rt off post tc sb (fun h => by rw [rb']; exact hsp h)
      hpure P (fun st D e m => by
        rw [rb']
        exact hcall st D (e.trans rb') (m.trans mb))
  refine ⟨st, v, t1, t, est.trans rb', mst.trans mb, hP, hrun.trans ht, hm, ?_⟩
  rw [hr, rb']

end CertiFFI.Card.Rules.Release.Export.KitLoadPost
end
