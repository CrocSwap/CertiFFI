/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoadFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load

/-! Scalar read facts across the register and fetch frames of a CT0 word. -/
open IsaWitness.Release.TwoRun.ScalarLoad (Facts)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
open ScalarLoad LdpReadFacts
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {len : Nat} {s t : State} {w : BitVec 32} {pub : Nat → Prop} {va : BitVec 64}

open IsaWitness.Release.TwoRun.LdpScope

theorem update {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : Facts pub va s) (hc : cfgAt s s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    Facts pub va { s with mem := applyUpdate c.ee s.mem upd } := by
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
    by rw [view.readByte]; exact h.read⟩

private theorem free : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, BookFree l = true := by decide +kernel

theorem move (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (h : Facts pub va s) : Facts pub va t := by
  have step : StepReady t := ⟨wc.off,wc.user,⟨wc.emu,wc.edesr⟩,wc.btt⟩
  exact ⟨ldpScope_of_agree hag hm hv step wc.ns enc
    (IsaWitness.Std.Leak.FetchND.V3.hde_of_off wc.off) h.scope,
    by rw [hv.readByte]; exact h.read⟩

theorem reg (h : Facts pub va s) (hk : ObsKeep s t) (hm : t.mem = s.mem)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Facts pub va t :=
  move (fun l hl => hk.out l (free l hl)) hm hk.view wc enc h

theorem fetch {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : Facts pub va s) (hk : ObsKeep s t)
    (hc : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,upd))
    (hm : t.mem = applyUpdate c.ee s.mem upd)
    (old : WordCore w s) (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Facts pub va t := by
  rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at hc
  let u := {s with mem := applyUpdate c.ee s.mem upd}
  have eq : t.mem = u.mem := hm
  exact move (s := u) (fun l hl => hk.out l (free l hl)) eq
    (ViewKeep.viewKeep_of_cfg_mem (fun y => (hk.view.cfg y).trans
      (cfgAt_with_mem s _ y).symm) eq) wc enc (update h hc ok old.sep)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Load
end
