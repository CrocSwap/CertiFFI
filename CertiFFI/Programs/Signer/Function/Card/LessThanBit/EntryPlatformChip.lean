/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParamsConf
public import IsaWitness.Chip.Export.EntryCore
public import IsaWitness.Chip.Export.EntryMatch
import IsaWitness.Chip.Export.DeploymentFacts
import IsaWitness.Chip.Export.EntryFeatures
import IsaWitness.Chip.Export.EntryFeaturesOff

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Use the caller's PE at this state. The OS id view alone does not identify it. -/
theorem selectedMatch {s : State} (pe : Fin gb10.peCount)
    (cpu : CoreMatches (gb10.core pe) s.regs)
    (sve : Register.__max_implemented_sveveclen.get s.regs = 128) :
    MatchesChipFull gb10 s.regs :=
  (matchesChipFull_iff s.regs).mpr ⟨⟨pe, cpu⟩, sve⟩

/-- B35, B41 and B42 at one endpoint. Only the cycle fields see the SEE reset.
The census and EL3 controls are independent of the processor identity. -/
theorem chipAt {s : State} (pe : Fin gb10.peCount)
    (cpu : CoreMatches (gb10.core pe) s.regs)
    (sve : Register.__max_implemented_sveveclen.get s.regs = 128)
    (fw : EntryFirmware s.regs) (counts : CensusReady s.regs) : ChipConfAt s := by
  have m := selectedMatch (s := s) pe cpu sve
  have c := entryCore s m
  have live := c.intCfg.1
  have census : CensusReady (seeReset s).regs :=
    ⟨counts.debugResources, counts.pmuCounters, counts.paMax, counts.zeroBlock,
     counts.brbeRecords, counts.rmeDependencies, counts.encoding.res0Walk,
     counts.encoding.mairEncodings, counts.encoding.gptConfig, counts.encoding.realmEL2⟩
  exact ⟨⟨live.1, live.2.2.1, gb10_params (matchedAtReset (s := s) m),
    c.securityEncoding, census, c.intCfg, nonSecureAtReset (s := s) c fw,
    fun _ => fw.gcsEn, c.ls64Dep, c.noMteStoreOnly, c.mte4PAuth2,
    fun _ => fw.esm, fun _ _ => fw.piEn⟩, entryFeatures m, entryFeaturesOff m⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
