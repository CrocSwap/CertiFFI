/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SingleSteps
public import CertiFFI.Card.Entry.CallSafety.ThreadRead
public import CertiFFI.Card.Walk.Mrs
public import CertiFFI.Card.Walk.DirectReady
/-! The step `mrs xN, tpidr_el0`, and that every certified run of our own steps keeps the thread register. `paths` writes a step with `stepThread`.
The rules that use it are in JointClaimThread.lean. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export.S3RebuildCfg (rLocs rLocs_sub rebuildLocs tc_sub)
open IsaWitness.Forms.System.Missing11
open ArmFull
open IsaWitness.Std.Translate (el0ReadByte?)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- The thread register is the same in both states, and if programs could read it, they still can. -/
def ThreadSame (v t : State) : Prop :=
  ArmFull.Register.TPIDR_EL0.get t.regs = ArmFull.Register.TPIDR_EL0.get v.regs ∧ (Step.FgtTpidrOff (seeReset v).regs → Step.FgtTpidrOff (seeReset t).regs)

theorem ThreadSame.refl (s : State) : ThreadSame s s := ⟨rfl, id⟩
theorem ThreadSame.trans {a b c : State} (x : ThreadSame a b) (y : ThreadSame b c) : ThreadSame a c := ⟨y.1.trans x.1, fun h => y.2 (x.2 h)⟩

private theorem bankSame {pub : List Loc} {a b : Regs} (h : Agree pub a b) {reg : Bank_BitVec_64} (m : Loc.bBitVec_64 reg ∈ pub) : a.bank_BitVec_64 reg = b.bank_BitVec_64 reg := by
  have e := congrArg (fun r => r.bank_BitVec_64 reg) (h _ m)
  simpa [Loc.copy] using e

/-- Every certified run of our own steps keeps the thread register, and the settings that let programs read it. -/
theorem ThreadSame.run {E : Env} {n : Nat} {a b : State} (go : Run E n a b) : ThreadSame a b := by
  refine ⟨go.extra.2.2.2.1, fun fg => ?_⟩
  have h := go.agree
  have hF : (Loc.field .FeatureImpl) ∈ rebuildLocs := rLocs_sub _ (by simp [rLocs, IsaWitness.Std.Cycle.InstrFrame.cfgLocs])
  refine Step.fgt_congr ?_ ?_ ?_ fg
  · have := congrArg (fun q : Regs => q.FeatureImpl) (h _ hF)
    simpa [Loc.copy] using this
  · exact bankSame h (reg := .SCR_EL3) (tc_sub _ (by simp [ArchFacts.translationControlLocs]))
  · exact bankSame h (reg := .HCR_EL2) (tc_sub _ (by simp [ArchFacts.translationControlLocs]))

/-- A path of the tool also keeps the thread register: it can stand before and between two `mrs`. -/
theorem _root_.CertiFFI.Card.Entry.RecordedContractN.thread {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {n : Nat} {pc next : BitVec 64} {P Q : State → Prop} {s : State}
    (path : RecordedContractN plan E scope n pc next P Q) : RecordedContractN plan E scope n pc next (fun u => P u ∧ ThreadSame s u) (fun v => Q v ∧ ThreadSame s v) := by
  rintro u here ⟨pre, same⟩
  obtain ⟨v, go, there, post, log⟩ := path u here pre
  exact ⟨v, go, there, ⟨post, same.trans (.run go)⟩, log⟩

/-- Where the instruction stands, as `MoreSteps.Site`, but without `Continues`: the form of every MRS in the model is too broad for that check, see `Ready.direct`. -/
structure ThreadSite (plan : AccessPlan) (E : Env) (pc next : BitVec 64) (rt : BitVec 5) : Prop where
  good : E.Safe
  det : CodeDet E.code
  mem : E.code pc (Mrs.encode (Step.tpidrFields rt))
  after : ∃ w, E.code next w
  inc : pc + 4 = next
  row : plan pc = some (.mrs (Step.tpidrFields rt), 1)
  cf : classifyForm (Mrs.encode (Step.tpidrFields rt)) = some Mrs.form
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Mrs.encode (Step.tpidrFields rt)) = true
  ne : (Mrs.encode (Step.tpidrFields rt)).extractLsb' 12 20 ≠ IsaWitness.Release.Export.SvebM1b.eretTop

/-- What the kernel computes about the word. -/
def threadOk (rt : BitVec 5) : Bool :=
  decide (classifyForm (Mrs.encode (Step.tpidrFields rt)) = some Mrs.form) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (Mrs.encode (Step.tpidrFields rt)) &&
    decide ((Mrs.encode (Step.tpidrFields rt)).extractLsb' 12 20 ≠ IsaWitness.Release.Export.SvebM1b.eretTop)

theorem threadSite {plan : AccessPlan} {E : Env} {pc next : BitVec 64} {rt : BitVec 5} (good : E.Safe) (det : CodeDet E.code) (row : plan pc = some (.mrs (Step.tpidrFields rt), 1))
    (mem : E.code pc (Mrs.encode (Step.tpidrFields rt))) (after : ∃ w, E.code next w) (inc : pc + 4 = next) (ok : threadOk rt = true) : ThreadSite plan E pc next rt := by
  unfold threadOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
  exact ⟨good, det, mem, after, inc, row, ok.1.1, ok.1.2, ok.2⟩

/-- One step that writes no memory, as a run, if the registers of the translation are known to be kept. -/
theorem stepDirect {E : Env} (good : E.Safe) {pc next : BitVec 64} {w w' : BitVec 32} {s t : State} (mem : E.code pc w) (after : E.code next w') (atPC : s.regs._PC = pc) (cur : Cursor E.code s pc w)
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t) (hp : t.regs._PC = next) (kept : Agree rebuildLocs (seeReset s).regs t.regs) (bt : t.regs.PSTATE.BTYPE = 0#2)
    (extra : IsaWitness.Release.Export.SvebM1b.ExtraKept s.regs t.regs) (vec : ∀ r : Fin 32, (t.regs._Z[r]).extractLsb' 0 128 = (s.regs._Z[r]).extractLsb' 0 128)
    (noWrite : ∀ q : BitVec 64, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q) : Run E 1 s t ∧ At E next t := by
  have frame := IsaWitness.Release.Export.Walk.Region.ownWrites_of_noWrite (W := TagClosed E.writes) noWrite
  have codeFrame : ∀ q b, E.code q b → ∀ i < 4, el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? (seeReset s) (q + BitVec.ofNat 64 i) := fun q b hb i hi => by
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
    exact frame (q + BitVec.ofNat 64 i) (good.codeByteLow hb hi) (good.clear q b hb i hi)
  obtain ⟨ready, small, sep, image, walk, agree⟩ := Ready.direct cur.ready (code := E.code) cur.small cur.sep cur.image cyc kept hp (by rw [good.half after, good.half mem]) after codeFrame
  exact ⟨Run.ofStep good mem atPC cur cyc walk agree extra vec frame (fun _ => bt), hp, w', after, ready, small, .inl bt, sep, image⟩

/-- One step from `pc` to `next` that reads the thread register, as `RecordedContractN` for other steps. -/
def ThreadContract (plan : AccessPlan) (E : Env) (pc next : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E pc s → P s → ∃ t, Run E 1 s t ∧ At E next t ∧ Q t ∧ AtThreadRead plan E s

/-- `mrs xN, tpidr_el0`. Behind it xN holds what the thread register held in `s`. `free`: programs may read it, a premise of the statement (`Header.threadReadable`). -/
theorem stepThread {plan : AccessPlan} {E : Env} {pc next : BitVec 64} {s : State} {out : StateSnap} (rt : BitVec 5)
    (h : ThreadSite plan E pc next rt) (dst : rt.toNat < 31) (free : Step.FgtTpidrOff (seeReset s).regs) :
    ThreadContract plan E pc next (fun u => atSnap s out u ∧ ThreadSame s u)
      (fun v => atSnap s ⟨out.g.setIfInBounds rt.toNat (ArmFull.Register.TPIDR_EL0.get s.regs), out.sp, out.fl, out.V⟩ v ∧ ThreadSame s v) := by
  rintro u here ⟨snap, same⟩
  obtain ⟨_, after⟩ := h.after
  obtain ⟨atPC, w', mem', cur⟩ := here
  obtain rfl := h.det pc w' _ mem' h.mem
  obtain ⟨t, _, _, lp, agree, bt, _⟩ := mrs cur.ready rt h.cf rfl dst h.nr h.ne cur.bt (same.2 free) cur.sep
  have hp : t.regs._PC = next := by rw [lp.pc, atPC]; exact h.inc
  obtain ⟨go, there⟩ := stepDirect h.good h.mem after atPC cur lp.cycle hp agree bt lp.kept.2 lp.kept.1.2.2.2.2.2.2 lp.frame
  refine ⟨t, go, there, ⟨⟨snap.1.trans go.walk, ?_, ?_, ?_, ?_⟩, same.trans (.run go)⟩, ⟨.mrs (Step.tpidrFields rt), rfl, by rw [atPC]; exact h.row, by rw [atPC]; exact h.mem⟩⟩
  · show t.regs.gpr = out.g.setIfInBounds rt.toNat (ArmFull.Register.TPIDR_EL0.get s.regs)
    rw [lp.gpr, snap.2.1, same.1]
  · rw [lp.kept.1.1, snap.2.2.1]
  · exact flagsMatch_of_eq snap.2.2.2.1 lp.flags.1 lp.flags.2.1 lp.flags.2.2.1 lp.flags.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, lp.frame q hq.low]
    exact snap.2.2.2.2 q hq

end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
