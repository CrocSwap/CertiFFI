/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroDecode

/-! Paired read facts across the register and fetch frames of a CT0 word. -/
open IsaWitness.Release.TwoRun.LdpExact (FactsAtN Op addr seen)
open IsaWitness.Release.TwoRun.LdpReadFacts (bigEndPre_of_userCtx)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Pop
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
open LdpExact LdpReadFacts
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {n : Nat} {s t : State} {w : BitVec 32} {pub : Nat → Prop} {anchor va : BitVec 64}

private theorem free : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, BookFree l = true := by decide +kernel

open IsaWitness.Release.TwoRun.LdpScope

theorem update {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : FactsAtN n pub anchor va s) (hc : cfgAt s s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    FactsAtN n pub anchor va { s with mem := applyUpdate c.ee s.mem upd } := by
  obtain ⟨alt,mem,eq⟩ : ∃ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      alt.update = upd := by
    unfold okResult at ok
    split at ok
    · rename_i e
      injection ok with ok
      injection ok with _ hu
      exact ⟨_,by rw [e]; exact List.mem_singleton_self _,hu⟩
    cases ok
  subst upd
  have view := ViewKeep.viewKeep_leafUpdate hc mem sep
  exact ⟨ldpScope_applyUpdate hc rfl mem h.scope,
    IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_leafUpdate hc mem
      (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    view.sep h.sep,h.low,fun i hi => by rw [view.readByte]; exact h.bytes i hi,
    fun i hi => view.leaf _ (h.normal i hi)⟩

theorem move (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (h : FactsAtN n pub anchor va s) : FactsAtN n pub anchor va t := by
  have step : StepReady t := ⟨wc.off,wc.user,⟨wc.emu,wc.edesr⟩,wc.btt⟩
  have hle := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree hag
    (bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) (bigEndPre_of_userCtx wc.user)
    h.backed.littleEndian
  exact ⟨ldpScope_of_agree hag hm hv step wc.ns enc
    (IsaWitness.Std.Leak.FetchND.V3.hde_of_off wc.off) h.scope,
    IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_of_cfg_mem hv.cfg hm hle h.backed,
    hv.sep h.sep, h.low, fun i hi => by rw [hv.readByte]; exact h.bytes i hi,
    fun i hi => hv.leaf _ (h.normal i hi)⟩

theorem reg (h : FactsAtN n pub anchor va s) (hk : ObsKeep s t) (hm : t.mem = s.mem)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    FactsAtN n pub anchor va t :=
  move (fun l hl => hk.out l (free l hl)) hm hk.view wc enc h

theorem fetch {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : FactsAtN n pub anchor va s) (hk : ObsKeep s t)
    (hc : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,upd))
    (hm : t.mem = applyUpdate c.ee s.mem upd)
    (old : WordCore w s) (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    FactsAtN n pub anchor va t := by
  rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at hc
  let u := {s with mem := applyUpdate c.ee s.mem upd}
  have eq : t.mem = u.mem := hm
  exact move (s := u) (fun l hl => hk.out l (free l hl)) eq
    (ViewKeep.viewKeep_of_cfg_mem (fun y => (hk.view.cfg y).trans
      (cfgAt_with_mem s _ y).symm) eq) wc enc (update h hc ok old.sep)


theorem spObs (hk : ObsKeep s t) : t.regs.SP_EL0 = s.regs.SP_EL0 := by
  have e := congrArg (fun q : Regs => q.SP_EL0) (hk.out (.field .SP_EL0) (by decide +kernel))
  exact e.symm

theorem baseObs (hk : ObsKeep s t) (rn : BitVec 5) :
    IsaWitness.Release.Export.KitLdpPost.baseVal rn t.regs = IsaWitness.Release.Export.KitLdpPost.baseVal rn s.regs := by
  unfold IsaWitness.Release.Export.KitLdpPost.baseVal
  have e : t.regs.gpr = s.regs.gpr := by
    ext i hi : 1
    exact hk.gpr ⟨i,hi⟩
  simp only [spObs hk,IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,e]

theorem addrObs (x : Op) (hk : ObsKeep s t) : addr x t = addr x s := by
  unfold addr IsaWitness.Release.Export.KitLdpExact.address seen
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_see,IsaWitness.Release.Export.KitLdpPost.baseVal_see,baseObs hk]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Pop
