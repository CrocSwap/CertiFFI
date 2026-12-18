/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Gate
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts

@[expose] public noncomputable section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.St1bBi
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1.St1bBi
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength Bytes
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

def Writes (x : Fields) (r : Regs) (y t : State) : Prop :=
  let vl := (lengthAt r).toNat
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) r
  let ids := (List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i
  let addr := address x.imm4.toInt (lanes x vl) (base x.rn r)
  let src := zValue (zt x) vl r
  ∃ seed, let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
          ByteFold (fun i a b => ∃ v, Mem_set (addr i) 1 acc (lowByte src (width x) i) a = .ok v b)
            (fun _ _ _ => False) ids y t ids none

theorem selectedWrites {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
    (chip : MatchesChipFull gb10 s.regs) (ram : DataMemoryBacked s)
    (memory : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (ready : Ready .st1bBi s) (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () t)
    (x : Fields) (word : encode x = w) :
    let r := Register.SEE.set DeltaKey.st1bBi.desc.see s.regs
    t.regs = r ∧ (idleMask x (lengthAt s.regs).toNat s.regs → t.mem = s.mem) ∧
      ∃ y, y.regs = r ∧ y.mem = s.mem ∧ y.events = s.events ∧ Writes x s.regs y t := by
  subst w
  obtain ⟨regs, u, hr, hm, he, run⟩ := storeBiSuccess chip ram memory inv ready hit ok
  let vl := (lengthAt s.regs).toNat
  have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs hr
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready _ inv.1.1.1)
  have finishRun : (finish x vl).run u = .ok () t := by
    simp only [storeFinish, ite_true, field_size, field_imm4, field_pg, field_rn, field_zt] at run
    exact run
  obtain ⟨y, seed, fr, cut⟩ := finishCut x vl u
  have yr : y.regs = u.regs := congrArg (·.regs) fr
  have ym : y.mem = s.mem := (congrArg (·.mem) fr).trans hm
  rcases cut with walk | ⟨_, _, fault⟩
  · have ran := walk.symm.trans finishRun
    unfold transfer at ran
    refine ⟨regs, ?_, y, yr.trans hr, ym, (congrArg (·.events) fr).trans he, ?_⟩
    · intro idle
      have valid : width x ∈ [8,16,32,64] :=
        (by decide : ∀ q : BitVec 2,
          Sail.Int.toNatChecked (Int.shiftl 8 q.toNat) ∈ [8,16,32,64]) x.size
      erw [hr, lanes, sve_inactive_store _ _ _ _ _ valid idle] at ran
      change EStateM.Result.ok () y = _ at ran
      cases ran
      exact ym
    · let acc := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed y.regs
      let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let src := zValue (zt x) vl s.regs
      let addr := address x.imm4.toInt (lanes x vl) (base x.rn s.regs)
      have step : (store m src (width x) (lanes x vl) addr acc).run y = .ok () t := by
        unfold acc
        rw [yr, hr]
        rw [hr] at ran
        exact ran
      rcases storeFold m src (width x) (lanes x vl) addr acc y with
        ⟨_, fold, good⟩ | ⟨_, _, _, _, _, bad⟩
      · rw [step] at good
        cases good
        exact ⟨seed, fold⟩
      · rw [step] at bad; cases bad
  · have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs yr phase
    have chipY : MatchesChipFull gb10 y.regs := by rw [yr, hr]; exact chip
    obtain ⟨_, bad, _⟩ := spFaultEvents y live chipY
    rw [fault, bad] at finishRun
    cases finishRun

end CertiFFI.Card.Rules.Std.SveV1.St1bBi
