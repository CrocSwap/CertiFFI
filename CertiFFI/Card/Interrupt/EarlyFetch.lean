/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.EarlyScope
public import CertiFFI.Card.Interrupt.Config
import CertiFFI.Card.Rules.Release.Export.S3RebuildR
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
namespace CertiFFI.Card.Interrupt.EarlyControls
open OSWitness.Machine (VA)
open OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

/-- A translation fault needs no mapping. On success every aligned instruction
lane has its own translated address and the Y contract supplies RAM for it. -/
theorem fetchAt {s : State} {P : VA → Prop} {l : LinuxK}
    (h : EarlyControls s) (backed : DataMemoryBacked s) (mem : Mem.Store.MemPremises s)
    (host : ∀ v c, cfgAt s v = some c → c.regime = .Regime_EL20)
    (clean : ∀ c, cfgAt s s.regs._PC = some c →
      (translate c (memOf s) fetchAccess s.regs._PC).residuals = [])
    (aligned : s.regs._PC.toNat % 4 = 0)
    (access : EntryY.AccessOK (TagClosed P) l s)
    (code : ∀ i < 4, P (s.regs._PC + BitVec.ofNat 64 i)) : FetchReadyAt s := by
  obtain ⟨c,acc,got,sc,oa⟩ := h.scope backed
  have fa := IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access got
  have res := clean c sc.cfg
  refine h.fetch backed got ?_ (by rw [fa]; exact res) (host _ _ sc.cfg)
  rcases IsaWitness.Release.Export.S3RebuildR.fetch_alts_cases c (memOf s) _ res with ⟨pa,up,ok⟩ | ⟨k,lvl,fault⟩
  · have lane (i : Nat) (hi : i < 4) : BackedRam s (pa + i) := by
      obtain ⟨cfg,walk⟩ :=
        IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts.fetchWord_translateLane
          (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s _ c sc.cfg aligned pa up ok i hi
      have tr : el0FetchPA? s (s.regs._PC + BitVec.ofNat 64 i) = some (pa + i) := by
        unfold el0FetchPA?
        unfold fetchAccess at walk
        simp only [cfg,Option.bind_eq_bind,Option.bind_some,walk,pure]
      exact (access.ram _ _ ⟨_,code i hi,rfl⟩ (.inr (.inr tr))).1
    obtain ⟨attrs,n,g,alts⟩ := IsaWitness.Release.Export.S3RebuildR.okResult_alts ok
    refine .mapped sc mem ?_
    intro alt ha
    rw [fa,alts,List.mem_singleton] at ha
    subst alt
    refine ⟨pa,attrs,n,g,rfl,fun i hi => (lane i hi).2,
      IsaWitness.Release.Export.WordRunOfCode.hpa_of_oa (u := s) oa pa up ok,?_⟩
    intro i hi
    exact IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.applyUpdate_isSome
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) _ _ _ _ (lane i hi).1
  · exact .fault k lvl sc mem (by rw [fa]; exact fault)

end CertiFFI.Card.Interrupt.EarlyControls
end
