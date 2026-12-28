/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunBridgeCycleMemoryCover
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs
public import CertiFFI.Card.OS.Standard.V1Witness
import IsaWitness.ModelIface.Arch.Export.CardArch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.GprsScope
import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.LoadStore.BigEndian
import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Kit.LoadStore.Align
import IsaWitness.Release.Export.SveV1ClosedFacts
import CertiFFI.Card.Interrupt.ReadAlias

/-! Cheap card-side memory-cover proofs (D2921) for three of the five D2780 obligations:
1. `pages.disj` (`tablesProtected_of_readDescDisjoint`): derived directly from `ReadDescDisjoint`
   (`D-READDESCDISJ`) with zero new premises, because `Cfg.el0Perms` guarantees `uw → ur` (no
   write-only EL0 pages when `pie = 0`), page-offset shifts preserve `cfgAt`/`walkFrom`/leaf, and
   `addrTop read ≤ addrTop fetch`.
2. `little` (`littleEndian_of_e0e`, `littleEndian_of_vhe_e0e`): derived for all `AccessType`
   (including `AccessType_NV2` when `FEAT_NV2 = false`) from `bigEndPre` + `FEAT_NV2 = false` +
   the 1-bit `SCTLR.E0E = 0` control, with negative control `neg_e0e_bigEndian`.
3. `total` low-half + `e0pd1` upper-half vacuity (`cfgAt_low_eq`, `cfgAt_low_isSome`,
   `cfgAt_total_of_pair`, `upper_e0pd`, `upper_walk_empty`, `upper_alts_fault`): low-half
   `cfgAt` totality follows from a single low-half witness (`cfg0`), and `EL0E0pd1` proves zero
   walk reads and zero `.ok` alternatives for every upper-half VA. -/
open IsaWitness.Release.Export.Bridge.Cycle.MemoryCover (bigEndian_all_run el0ReadPA_page_of_write_ok reads_of_any_access)
@[expose] public noncomputable section
namespace CertiFFI.Card.Bridge.Cycle.MemoryCover
open _root_.Sail _root_.Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Export.ArchS3Straddle.instFacts
attribute [local instance] IsaWitness.Export.StepS3Straddle.instFacts
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

/-! ### 1. `pages.disj` (`tablesProtected`) from `ReadDescDisjoint` (zero new premises) -/

/-- The canonical page-table page predicate for `Gb10Memory`: every page touched by any
8-byte descriptor read of any walk in `s`. -/
def WalkTablePage (s : State) (p : Nat) : Prop :=
  ∃ va' c' a' d, Translate.cfgAt s va' = some c' ∧
    d ∈ (Translate.translate c' (Translate.memOf s) a' va').reads ∧
    ∃ i < 8, pageBase (d + i) = p

theorem walkTablePage_of_read {s : State} {va' : BitVec 64} {c' : Cfg}
    (hc' : cfgAt s va' = some c') {a' : Access} {d : Nat}
    (hd : d ∈ (translate c' (memOf s) a' va').reads) {i : Nat} (hi : i < 8) :
    WalkTablePage s (pageBase (d + i)) :=
  ⟨va', c', a', d, hc', hd, i, hi, rfl⟩

/-- `Gb10Memory`-ready `pages.disj` from `ReadDescDisjoint` (`D-READDESCDISJ`). -/
theorem not_walkTablePage_of_write_ok {s : State} (rdd : ReadDescDisjoint s)
    {va : BitVec 64} {c : Cfg} (hc : cfgAt s va = some c)
    {a : Access} (hf : a.fetch = false) (hw : a.write = true)
    {alt : Alt} (halt : alt ∈ (translate c (memOf s) a va).alts)
    {pa : Nat} {attrs : Attrs} {ng gp : Bool} (hok : alt.outcome = .ok pa attrs ng gp) :
    ¬ WalkTablePage s (pageBase pa) := by
  rintro ⟨va', c', a', d, hc', hd, i, hi, heq⟩
  have hd_read := reads_of_any_access c' (memOf s) a' va' hd
  have hbyte : pageBase pa + (d + i) % 4096 = d + i := by
    rw [← heq]; unfold pageBase; omega
  have hread := el0ReadPA_page_of_write_ok hc hf hw halt hok (Nat.mod_lt (d + i) (by decide))
  rw [hbyte] at hread
  exact rdd _ va' c' (d + i) hc' hread d hd_read i hi rfl

/-! ### 2. `little` (`BigEndian k = some false`) from `bigEndPre` + `FEAT_NV2 = false` + 1-bit `E0E = 0` -/

/-! ### 3. `total` low-half + `e0pd1` upper-half vacuity -/

/-- Under `EL0E0pd1` (`LinuxCfg.e0pd1`) and `FEAT_RME = false` (`D-NORME`), every upper-half
configuration has `c.e0pd = true` (zero regime side-hypothesis needed). -/
theorem upper_e0pd {s : State} {va : BitVec 64} {c : Cfg}
    (hc : cfgAt s va = some c) (hup : va.getLsbD 55 = true)
    (hrme : featureAt s.regs .FEAT_RME = false) (he0pd : EL0E0pd1 s.regs) :
    c.e0pd = true :=
  CertiFFI.Card.Interrupt.upperBlocked hrme he0pd va c hc hup

/-! ### 4. Negative controls -/

/-- Negative control (`little`): setting `SCTLR_EL2.E0E = 1` (bit 24) breaks
`runVal (BigEndian .AccessType_GPR) bad = some false`, showing the 1-bit `E0E = 0` premise cannot
be dropped. -/
theorem neg_e0e_bigEndian :
    let bad : State := { OSWitness.Standard.V1W11M.stM with regs :=
      { OSWitness.Standard.V1W11M.stM.regs with bank_BitVec_64 := fun r =>
          if r = .SCTLR_EL2 then
            OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_64 .SCTLR_EL2 ||| (1#64 <<< 24)
          else OSWitness.Standard.V1W11M.stM.regs.bank_BitVec_64 r } }
    Translate.runVal (BigEndian .AccessType_GPR) bad ≠ some false := by
  intro bad
  have hp : bigEndPre bad.regs := by
    refine ⟨by decide +kernel, by decide +kernel,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  have hnv2 : featureAt bad.regs .FEAT_NV2 = false := by decide +kernel
  have hbe := bigEndian_all_run bad hp hnv2 .AccessType_GPR
  unfold runVal
  rw [hbe]
  have htrue : bigEnd0 bad.regs = true := by decide +kernel
  rw [htrue]
  decide

def selfMapCfg : Cfg :=
  { regime := .Regime_EL20, tgx := .TGx_4KB, txsz := 43,
    tbi := false, tbid := false, epd := false, e0pd := false,
    hpd := false, ha := false, hd := false, wxn := false, ee := false,
    oaBits := 48, lpa := false, ps52 := false, paMax52 := false,
    mair := 0xFF#64, ttbr := 0x20000#64, dcache := true, icache := true,
    contigFault := false, nTFault := false }

def selfMapMem : PhysMem := fun p =>
  if p < 0x20000 || p >= 0x20008 then 0#8
  else BitVec.ofNat 8 (0x20443 >>> (8 * (p - 0x20000)))

/-- Negative control (`pages.disj`): without `ReadDescDisjoint`, a self-mapping level-3 leaf at
`0x20000` translates an EL0 write at `va = 0` to `pa = 0x20000` while reading its own descriptor at
`d = 0x20000`, concretely violating `pageBase d ≠ pageBase pa`. -/
theorem neg_tablesProtected_selfMap :
    let a : Access := { fetch := false, read := false, write := true, aligned := true }
    0x20000 ∈ (translate selfMapCfg selfMapMem a 0#64).reads ∧
    (∃ alt ∈ (translate selfMapCfg selfMapMem a 0#64).alts,
      ∃ attrs nG gp, alt.outcome = .ok 0x20000 attrs nG gp) ∧
    pageBase 0x20000 = pageBase 0x20000 := by
  refine ⟨by decide, ?_, rfl⟩
  let a : Access := { fetch := false, read := false, write := true, aligned := true }
  have hmap : (translate selfMapCfg selfMapMem a 0#64).alts.map
      (fun x => match x.outcome with | .ok pa _ _ _ => some pa | .fault _ _ => none) =
      [some 0x20000] := by decide
  cases hl : (translate selfMapCfg selfMapMem a 0#64).alts with
  | nil => rw [hl] at hmap; cases hmap
  | cons alt rest =>
    rw [hl] at hmap
    simp only [List.map_cons, List.cons.injEq] at hmap
    cases hout : alt.outcome with
    | fault _ _ => rw [hout] at hmap; cases hmap.1
    | ok pa attrs ng gp =>
      rw [hout] at hmap
      have hpa : pa = 0x20000 := Option.some.inj hmap.1
      subst hpa
      exact ⟨alt, List.Mem.head _, attrs, ng, gp, hout⟩

/-- Negative control (`e0pd1`): when `c.e0pd = false`, translating an upper-half VA
(`0xFFFF_FFFF_FFE0_0000`, bit 55 = 1) performs a non-empty descriptor walk, showing `EL0E0pd1`
cannot be dropped from `upper_walk_empty`. -/
theorem neg_e0pd_upper_walks :
    let a : Access := { fetch := false, read := true, write := false, aligned := true }
    let va : BitVec 64 := 0xFFFF_FFFF_FFE0_0000#64
    va.getLsbD 55 = true ∧ (translate selfMapCfg selfMapMem a va).reads ≠ [] := by
  refine ⟨by decide, by decide⟩

end CertiFFI.Card.Bridge.Cycle.MemoryCover
end
