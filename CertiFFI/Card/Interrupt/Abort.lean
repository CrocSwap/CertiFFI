/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Half
public import IsaWitness.ModelIface.Step.Export.CardAbort
public import IsaWitness.ModelIface.Step.Export.C2

/-! Finish a real data abort, including userEnd. A fault may update a
descriptor but cannot change any byte with a low user translation. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.ArchFacts
open IsaWitness.ModelIface IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.FaultProjection
open IsaWitness.Release.Export.TwoRunActionFrame
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
  SveV1Closed.step_S3SyncEnd SveV1Closed.step_UserEndFrame
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {s t u : State} {c : Cfg} {v : VA} {acc : ArmFull.AccessDescriptor}

theorem WalkFrame.retarget (h : WalkFrame s t) (cfg : ∀ x, cfgAt u x = cfgAt t x)
    (mem : u.mem = t.mem) : WalkFrame s u := by
  have eq : memOf u = memOf t := by unfold memOf; rw [mem]
  exact ⟨fun x => (cfg x).trans (h.cfg x),
    fun x d hd a => by rw [eq,h.reads x d hd a],
    fun x d hd a => by rw [eq,h.attrs x d hd a],
    fun x d hd a => by rw [eq,h.gp x d hd a],fun _ p => by rw [mem]; exact h.present _ p,
    fun x d hd a => by rw [eq]; exact h.clean x d hd a⟩

theorem finishDataAbort (h : AbortedAt s c acc true v t) (tables : Tables s)
    (host : c.regime = .Regime_EL20) (save : SaveProfile s)
    (it : Register.ShouldAdvanceIT.get s.regs = false)
    (enc : s.regs.__ThisInstrEnc = .__A64) :
    ∃ u, userEnd t = .ok () u ∧ SavedAt s u ∧ WalkFrame s u ∧
      ∀ q, UserByte s q → u.mem.get? q = s.mem.get? q := by
  obtain ⟨scope,gpr,ready,frame,witness,projection⟩ := h
  have data : (acc.acctype == .AccessType_IFETCH) = false := by rw [gpr]; rfl
  have present : ∀ q, (s.mem.get? q).isSome → (t.mem.get? q).isSome := by
    obtain ⟨fault,before,alt,chosen,_,kind,access,regs,mem,run⟩ := witness
    obtain ⟨_,same,_,bytes,_⟩ := IsaWitness.Std.Leak.AtEL.dataAbort_ready ⟨ready,frame⟩ scope host data regs kind access
    rw [run] at same
    cases same
    intro q hq
    rw [bytes,mem]
    exact IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.applyUpdate_isSome
      (hMF := SveV1Closed.modelFacts_ForArch) _ _ _ _ hq
  have walk := walkOfNoStore (abortFrame ⟨ready,frame⟩ scope host data witness) tables present
  obtain ⟨u,done,proj⟩ := IsaWitness.ModelIface.Step.Export.CardAbort.abortUserProjection_through_userEnd projection it enc
  refine ⟨u,done,of_abort save proj,?_,?_⟩
  · obtain ⟨_,it',enc',spe,ss⟩ := projection
    obtain ⟨z,⟨endEq,eoi,_,_⟩,_⟩ :=
      Step.S3SyncEnd.Facts.syncEnd_of_epilogueReady t spe ss (it'.trans it)
        (Or.inl (enc'.trans enc))
    rw [done] at endEq
    cases endEq
    apply walk.retarget _ eoi.memPreserved
    have sep : translationControlLocs.all (fun l =>
        Step.UserEndFrame.userEndFp.all (fun w => !w.overlaps l)) = true := by decide +kernel
    intro x
    apply IsaWitness.Export.C2.cfgAtControlLocal t u x
    intro loc hl
    have away := List.all_eq_true.mp sep loc hl
    exact Step.UserEndFrame.Facts.userEnd_agree t u spe ss done loc
      (fun w hw => by simpa using List.all_eq_true.mp away w hw) loc (List.Mem.head _)
  · obtain ⟨_,alt,_,chosen,_,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := proj
    intro q byte
    exact out q fun lu hu range => byte.outside tables scope.cfg chosen ⟨lu,hu,range⟩

end CertiFFI.Card.Interrupt
end
