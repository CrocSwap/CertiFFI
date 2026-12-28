module
public import IsaWitness.Release.Export.EntryFetchCfg

public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import IsaWitness.ModelIface.Step.Export.UserFetchPayload
public import IsaWitness.ModelIface.Arch.Export.S3Straddle

/-!
# `NextWordFacts.hcfg` at the next cycle (card v2, `hN` from view facts)

`hcfg_next`: from a rebuild `Start` at `s`, the word's rebuild obligation and one user cycle,
the fetch configuration at the next PC of `seeReset t` is the same `c` (`cfgAt` is uniform on a
VA half, `cfgAt_sameVARange`, and the rebuild frame keeps the translation controls), with an
in-scope fetch access descriptor, given only that the next PC's fetch walk reads backed,
non-MMIO memory (`hdesc`, with the model's `isMMIO`; carried by the caller's code image).
-/

open IsaWitness.Release.Export.S3Rebuild (next_agree next_cfgCarry next_noReset)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public section

open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
namespace CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT

set_option autoImplicit false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [hEC : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

/-- **`hcfg` at the next cycle.** -/
theorem hcfg_next {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w) (hcyc : UserCycle real inv s t)
    (hoa : c.oaBits < 56)
    (hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55)
    (hdesc : ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
        (seeReset t).regs._PC).reads, ∀ i < 8,
      ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) :
    ∃ (c' : Translate.Cfg) (acc' : AccessDescriptor), ifetchAcc (seeReset t) = some acc' ∧
      Translate.InScope (seeReset t) (seeReset t).regs._PC acc' c' ∧ c'.oaBits < 56 := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have hIn0 : Translate.InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases B.H.tr <;> assumption
  have hc : Translate.cfgAt (seeReset t) (seeReset t).regs._PC = some c := by
    rw [cfgAt_of_agree (next_agree B hav hcyc),
      IsaWitness.ModelIface.Arch.S3Straddle.Facts.cfgAt_sameVARange (hMF := inferInstance)
        (seeReset s) _ _ hrange]
    exact hIn0.cfg
  obtain ⟨hK, -⟩ := next_kept B hav hcyc
  have hCE : CycleExecReady (seeReset t) :=
    ⟨⟨hK.ready.cfg.debugOff,
      ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above,
       hK.ready.securityEncoding, hK.ready.aa64el0, hK.ready.census.pmuCounters⟩,
      hK.ready.cfg.cycleReady, next_noReset B hcyc⟩,
     (next_cfgCarry B hav hcyc).nonSecure⟩
  obtain ⟨a, ha, scope⟩ := fetchScopeAt hCE hc hdesc
  exact ⟨c, a, ha, scope, hoa⟩

end CertiFFI.Card.Rules.Release.Export.SvebM1b
