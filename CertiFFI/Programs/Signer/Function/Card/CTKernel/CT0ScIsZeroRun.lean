/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0NsCard
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsZeroBlocks
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.AddSubImm
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.KitTwoRunStep
open CertiFFI.Card.Rules.Release.TwoRun (CT0ClaimV)
open CertiFFI.Card.Walk.CT1Lift (CT1KernelCert)
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk
open KitL1
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (WordCore EndCore ObsKeep)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound)
open CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false
variable (hidden : Nat → Bool)

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0RetCard
open IsaWitness.Forms.TwoRun
def retFields : Forms.Branch.RET.data.Fields := { Rn := 30#5 }

set_option maxRecDepth 100000 in
theorem ret_decodeExecute_spair (g : Nat → Bool)
    (lo : ∀ l ∈ kernelPub (callerGpr (fun _ => true) 7), l ∈ kernelPub g)
    (hiPub : ∀ l ∈ kernelPub g, l ∈ kernelPub (scIsZeroSecGpr 0))
    (sec : Nat → Prop) (r0 : Regs)
    (D E I : State → Prop) (hi : RetStepInvF I)
    (hd : ∀ s, D s → I s ∧ Register.SEE.get s.regs = -1)
    (he : ∀ s, I s → EndCore s ∧ E s) :
    SPairM eraseValue
      (kernelDLab g sec (CtScIsZero.words 7) r0 D)
      (kernelDLab g sec (CtScIsZero.words 7) r0 D)
      (kernelELab g sec E) Eq
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 7) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 7)) := by
  let A := kernelDLab g sec (CtScIsZero.words 7) r0 D
  have enc : Forms.Branch.RET.data.encode retFields = CtScIsZero.words 7 := by decide +kernel
  have hp := retWord_spairPF (er := eraseValue) (real := Rat)
    (P := kernelPub g) (pubMem := fun p => ¬ sec p)
    (R := A.sinv) retFields hi (fun s h => (hd s h.2.2).2)
    (lo _ (by decide +kernel)) (kernelPub_pc _)
    (fun l hl => (by decide +kernel : ∀ l ∈ kernelPub (scIsZeroSecGpr 0),
      IsaWitness.Forms.TwoRun.isVlow l = false) l (hiPub l hl))
    (fun _ => lo _ (by decide +kernel : Loc.gpr 30 ∈ kernelPub (callerGpr (fun _ => true) 7)))
    (by intro l hl; apply lo; revert l; decide +kernel)
    (by intro l hl; apply lo; revert l; decide +kernel)
    (lo _ (by decide +kernel))
    (by
      intro l hl
      have hh := hiPub l hl
      clear hl
      revert l
      decide +kernel)
  rw [enc] at hp
  refine SPairM.mono ?_ ?_ ?_ (fun _ _ h => h) hp
  · intro s t h
    exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem,
      profInv_noBti ((retStepInvF_iff.mp hi).prof s (hd s h.2.1.2.2).1).1,
      profInv_noBti ((retStepInvF_iff.mp hi).prof t (hd t h.2.2.2.2).1).1⟩,
      ⟨(hd s h.2.1.2.2).1, h.2.1⟩, ⟨(hd t h.2.2.2.2).1, h.2.2⟩⟩
  · intro s t h
    exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩, h.2.1.2, h.2.2.2⟩
  · intro s t h
    exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩, he s h.2.1, he t h.2.2⟩

theorem word7_decodeExecute_spair (sec : Nat → Prop) (r0 : Regs)
    (D E I : State → Prop) (hi : RetStepInvF I)
    (hd : ∀ s, D s → I s ∧ Register.SEE.get s.regs = -1)
    (he : ∀ s, I s → EndCore s ∧ E s) :
    SPairM eraseValue
      (kernelDLab (callerGpr hidden 7) sec (CtScIsZero.words 7) r0 D)
      (kernelDLab (callerGpr hidden 7) sec (CtScIsZero.words 7) r0 D)
      (kernelELab (callerGpr hidden 8) sec E) Eq
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 7) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words 7)) := by
  refine ret_decodeExecute_spair _ (callerPub_sup hidden 7) ?_ sec r0 D E I hi hd he
  exact kernelPub_mono (by intro i h; simp [scIsZeroSecGpr] at h; simp [callerGpr, scIsZeroSecGpr, h])

open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (WalkBaseM)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Bridge.Release.Export.InstructionFacts.TwoRun.FetchReadyFrame

structure LoadInv (r0 : Regs) (s : State) : Prop where
  ready : StepReady s
  walk : WalkBaseM r0 s
  prof : ProfInv s.regs
  icntr : featureAt s.regs .FEAT_PMUv3_ICNTR = false
  ns : NonSecureCycle s.regs

theorem loadInv_core (r0 : Regs) : LdpCoreInv r0 (LoadInv r0) := by
  refine ⟨fun _ h => h.ready.off, fun _ h => h.ready.user,
    fun _ h => (walkNonPubEq_iff.mpr (walkNonPubEq_of_walkBaseM h.walk)), ?_, ?_⟩
  · intro s t hr _ h
    obtain ⟨r, w, p, i, n⟩ := h
    refine ⟨stepReady_same_regs hr r, ?_, ?_, ?_, ?_⟩ <;>
      (try unfold WalkBaseM) <;> rw [hr] <;> assumption
  · intro v s h
    exact ⟨⟨debugOff_seeSet' v h.ready.off, (CT0AluCard.userCtx_seeSet s v).2 h.ready.user,
      ⟨h.ready.cycle.emulatorOff, h.ready.cycle.edesrZero⟩, h.ready.btt⟩, h.walk, h.prof, h.icntr, CT0NsCard.nonSecure_seeSet v h.ns⟩

theorem loadInv_write {r0 : Regs} (d : BitVec 5) (v : BitVec 64) (s : State)
    (h : LoadInv r0 s) :
    LoadInv r0 { s with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d v s.regs } := by
  have off := debugOff_writeX64' d v h.ready.off
  have user := (CT0AluCard.userCtx_writeX64 s d v).2 h.ready.user
  have ns := CT0NsCard.nonSecure_writeX64 d v h.ns
  obtain ⟨g, hg⟩ := CT0AluCard.writeX64_eq d v s.regs
  rw [hg] at off user ns ⊢
  exact ⟨⟨off, user, ⟨h.ready.cycle.emulatorOff, h.ready.cycle.edesrZero⟩, h.ready.btt⟩, h.walk, h.prof, h.icntr, ns⟩

def pairFields (k : Nat) : Forms.LoadStore.LdpOffset.Fields :=
  if k = 0 then ⟨1, 0, 9, 0, 8⟩ else ⟨1, 2, 11, 0, 10⟩

set_option maxRecDepth 100000 in
theorem pair_decodeExecute_spair (k : Nat) (hk : k < 2) (sec : Nat → Prop) (r0 : Regs)
    (D : State → Prop)
    (hd : ∀ s, D s → LoadInv r0 s ∧ LdpReadFacts (fun p => ¬ sec p) (pairFields k) s)
    (hr : ∀ s, (kernelDLab (callerGpr hidden k) sec (CtScIsZero.words k) r0 D).sinv s →
      UserReady Forms.LoadStore.LdpOffset.form s) :
    SPairM eraseValue
      (kernelDLab (callerGpr hidden k) sec (CtScIsZero.words k) r0 D)
      (kernelDLab (callerGpr hidden k) sec (CtScIsZero.words k) r0 D)
      (kernelELab (callerGpr hidden (k+1)) sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words k) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (CtScIsZero.words k)) := by
  let A := kernelDLab (callerGpr hidden k) sec (CtScIsZero.words k) r0 D
  have hcases : k = 0 ∨ k = 1 := by omega
  have hp := ldpWord_card (real := Rat) (R := A.sinv) (pub := kernelPub (callerGpr hidden k))
    (pubMem := fun p => ¬ sec p) (CtScIsZero.words k) (pairFields k)
    (by rcases hcases with rfl | rfl <;> decide +kernel)
    (List.mem_filter.mpr ⟨List.mem_append_left _ (by decide), rfl⟩) (kernelPub_pc _)
    (fun l hl hn => List.mem_filter.mpr ⟨List.mem_append_left _ hl, kernelKeep_of_ne _ hn⟩)
    (kernelPub_igp _) (by intro hn; apply callerPub_sup hidden k; rcases hcases with rfl | rfl <;> decide +revert +kernel)
    (loadInv_core r0) (loadInv_write _) (loadInv_write _)
    (fun s _ h => hr s h) (fun _ h => h.prof.1)
  have he : ∀ s, LoadInv r0 s → EndCore s ∧ True :=
    fun _ h => ⟨⟨h.ready.off, h.ready.user, h.icntr, h.ns⟩, trivial⟩
  refine SPairM.mono ?_ ?_ ?_ (fun _ _ h => h) hp
  · intro s t h
    have a := hd s h.2.1.2.2
    have b := hd t h.2.2.2.2
    exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, profInv_noBti a.1.prof, profInv_noBti b.1.prof⟩,
      ⟨a, h.2.1⟩, ⟨b, h.2.2⟩⟩
  · intro s t h
    exact ⟨⟨h.1.regs, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩, h.2.1.2, h.2.2.2⟩
  · intro s t h
    refine ⟨⟨?_, h.1.choice, h.1.occ, h.1.mem, trivial, trivial⟩, he s h.2.1.1, he t h.2.2.1⟩
    intro l hl
    apply h.1.regs l
    have hdj : ∀ l ∈ kernelPub (scIsZeroSecGpr (k+1)),
        (IsaWitness.Forms.Impl.LdstKit.xFp (pairFields k).Rt).all (fun w => !w.overlaps l) = true ∧
        (IsaWitness.Forms.Impl.LdstKit.xFp (pairFields k).Rt2).all (fun w => !w.overlaps l) = true := by
      rcases hcases with rfl | rfl <;> decide +kernel
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨kernelPub_mono (callerGpr_mono hidden k (by omega)) l hl, (hdj l (callerPub_sub hidden _ l hl)).1⟩, (hdj l (callerPub_sub hidden _ l hl)).2⟩

open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CtScIsZeroBlocks
open CertiFFI.Card.Rules.Std.Cycle (RunG)

set_option maxRecDepth 40000 in
/-- The seven-instruction body followed by a return to the caller's code. -/
theorem scIsZero_run (E : Env) (good : E.Safe) (det : CodeDet E.code)
    (s₀ : State) (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (V : Bytes) (lo hi lo' hi' : BitVec 64)
    (code : CodeAt E base) (ok : Block0Ok E s₀ base g sp fl V lo hi lo' hi')
    {retPC : BitVec 64} {retW : BitVec 32} (back : E.code retPC retW)
    (lr : (block0_out base g sp fl V lo hi lo' hi').g[30] = retPC)
    (s : State) (hs : At E (pcAt base 0) s ∧ atState s₀ g sp fl V s) :
    ∃ t, RunG (UserCycle Rat fullInventory) 8 s t ∧ At E retPC t := by
  have body := block0Timed E good det s₀ base g sp fl V lo hi lo' hi' code ok
  have retStep := stepRetTimed (s₀ := s₀) (sp := sp)
    (fl := (block0_out base g sp fl V lo hi lo' hi').fl) (V := V)
    good det ⟨30⟩ (code 7 (by decide)) back
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by have := good.low _ _ back; omega) lr
  obtain ⟨t, run, _, atRet, _⟩ := body.seq retStep s hs.1 hs.2
  exact ⟨t, run, atRet⟩

/-- Entry predicate for a call inside a larger code region. The two runs may
    choose different register files, memory snapshots and scalar limbs. -/
def scIsZeroStart (E : Env) (base retPC : BitVec 64) (s : State) : Prop :=
  At E (pcAt base 0) s ∧
  ∃ g sp fl V lo hi lo' hi',
    atState s g sp fl V s ∧ Block0Ok E s base g sp fl V lo hi lo' hi' ∧
    (block0_out base g sp fl V lo hi lo' hi').g[30] = retPC

theorem scIsZero_progress (E : Env) (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < 8 → ∀ s, reached (scIsZeroStart E base retPC) k s →
      ∃ u, UserCycle Rat fullInventory s u := by
  apply reached_progress
  rintro a ⟨ha, g, sp, fl, V, lo, hi, lo', hi', st, ok, lr⟩
  obtain ⟨t, run, _⟩ := scIsZero_run E good det a base g sp fl V lo hi lo' hi'
    code ok back lr a ⟨ha, st⟩
  exact ⟨t, run⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZero
end
