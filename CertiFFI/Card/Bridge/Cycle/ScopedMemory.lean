/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Cycle.MemoryCover
public import OSWitness.Deploy.Maintained

/-! D2929/D2930/D2934: Scoped data-memory backing (`ScopedDataMemoryBacked P`) and scoped
`OsMaintainedPremisesOn P` for cards whose memory footprint is statically bounded to a
VA predicate `P : BitVec 64 → Prop` (ordinary VMAs only; zero `[vvar]`/`[vdso]` claim).

`tablesProtected` (`pages.disj`) and `littleEndian` remain universal (discharged with zero
new premises via `MemoryCover.tablesProtected_of_readDescDisjoint` and
`MemoryCover.littleEndian_of_vhe_e0e`). Upper-half (`va[55] = 1`) walks and data translations
are discharged automatically via `MemoryCover.upper_e0pd` / `upper_walk_empty` / `upper_alts_fault`.
`DataMemoryBacked s` is recovered at `P := fun _ => True`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Bridge.Cycle
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Bridge.Cycle.MemoryCover
set_option autoImplicit false

/-- Scoped sibling of `IsaWitness.Std.Cycle.DataMemoryBacked`:
only `walkBacked` and `pageBacked` are guarded by `P : BitVec 64 → Prop`. -/
structure ScopedDataMemoryBacked (P : BitVec 64 → Prop) (s : State) : Prop where
  cfg : ∀ va : BitVec 64, (Translate.cfgAt s va).isSome
  walkBacked : ∀ (va : BitVec 64) c, P va → Translate.cfgAt s va = some c →
    ∀ a : Translate.Access, a.fetch = false →
    ∀ d ∈ (Translate.translate c (Translate.memOf s) a va).reads,
      ∀ i < 8, BackedRam s (d + i)
  pageBacked : ∀ (va : BitVec 64) c, P va → Translate.cfgAt s va = some c →
    ∀ a : Translate.Access, a.fetch = false →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      pageBase pa + 4096 ≤ 2 ^ 56 ∧ ∀ i < 4096, BackedRam s (pageBase pa + i)
  tablesProtected : ∀ (va : BitVec 64) c, Translate.cfgAt s va = some c →
    ∀ a : Translate.Access, a.fetch = false → a.write = true →
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
    ∀ (va' : BitVec 64) c', Translate.cfgAt s va' = some c' →
    ∀ a' : Translate.Access,
    ∀ d ∈ (Translate.translate c' (Translate.memOf s) a' va').reads,
      pageBase (d + 7) ≠ pageBase pa ∧ pageBase d ≠ pageBase pa
  littleEndian : ∀ k : AccessType, Translate.runVal (ArmFull.Functions.BigEndian k) s = some false

theorem ScopedDataMemoryBacked.ofDataMemoryBacked {P : BitVec 64 → Prop} {s : State}
    (h : DataMemoryBacked s) : ScopedDataMemoryBacked P s where
  cfg := h.cfg
  walkBacked := fun va c _ hc a hf d hd i hi => h.walkBacked va c hc a hf d hd i hi
  pageBacked := fun va c _ hc a hf alt halt pa attrs nG gp hok =>
    h.pageBacked va c hc a hf alt halt pa attrs nG gp hok
  tablesProtected := h.tablesProtected
  littleEndian := h.littleEndian

theorem ScopedDataMemoryBacked.mono {P Q : BitVec 64 → Prop} {s : State}
    (hPQ : ∀ va, Q va → P va) (h : ScopedDataMemoryBacked P s) :
    ScopedDataMemoryBacked Q s where
  cfg := h.cfg
  walkBacked := fun va c hq => h.walkBacked va c (hPQ va hq)
  pageBacked := fun va c hq => h.pageBacked va c (hPQ va hq)
  tablesProtected := h.tablesProtected
  littleEndian := h.littleEndian

theorem ScopedDataMemoryBacked.univ_iff (s : State) :
    ScopedDataMemoryBacked (fun _ => True) s ↔ DataMemoryBacked s :=
  ⟨fun h => ⟨h.cfg, fun va c => h.walkBacked va c trivial,
             fun va c => h.pageBacked va c trivial, h.tablesProtected, h.littleEndian⟩,
   ScopedDataMemoryBacked.ofDataMemoryBacked⟩

/-- Construct `ScopedDataMemoryBacked P s` using `MemoryCover`: only low-half (`va[55] = 0`)
`walkBacked`/`pageBacked` on `P` are required; upper-half vacuity, universal `tablesProtected`,
universal `littleEndian`, and `cfgAt` totality are discharged mechanically. -/
theorem ScopedDataMemoryBacked.ofMemoryCover {P : BitVec 64 → Prop} {s : State}
    {v₀ : BitVec 64} {c₀ : Translate.Cfg}
    (hcfg0 : Translate.cfgAt s v₀ = some c₀) (hlow0 : v₀.getLsbD 55 = false)
    (hhi : (Translate.cfgAt s (1#64 <<< 55)).isSome)
    (hrme : featureAt s.regs .FEAT_RME = false) (he0pd : EL0E0pd1 s.regs)
    (hrdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s)
    (hbe : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs)
    (hnv2 : featureAt s.regs .FEAT_NV2 = false)
    (hhost : IsaWitness.Std.SimdAccess.hostAt s.regs = true)
    (he0e : _get_SCTLRType_E0E (Register.SCTLR_EL2.get s.regs) = 0#1)
    (hwalkLow : ∀ (va : BitVec 64) c, P va → va.getLsbD 55 = false → Translate.cfgAt s va = some c →
      ∀ a : Translate.Access, a.fetch = false →
      ∀ d ∈ (Translate.translate c (Translate.memOf s) a va).reads,
        ∀ i < 8, BackedRam s (d + i))
    (hpageLow : ∀ (va : BitVec 64) c, P va → va.getLsbD 55 = false → Translate.cfgAt s va = some c →
      ∀ a : Translate.Access, a.fetch = false →
      ∀ alt ∈ (Translate.translate c (Translate.memOf s) a va).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
        pageBase pa + 4096 ≤ 2 ^ 56 ∧ ∀ i < 4096, BackedRam s (pageBase pa + i)) :
    ScopedDataMemoryBacked P s where
  cfg := cfgAt_total_of_pair hcfg0 hlow0 hhi
  walkBacked := fun va c hp hc a hf d hd i hi => by
    cases h55 : va.getLsbD 55 with
    | false => exact hwalkLow va c hp h55 hc a hf d hd i hi
    | true =>
      have he := upper_e0pd hc h55 hrme he0pd
      rw [upper_walk_empty c _ a va he] at hd
      cases hd
  pageBacked := fun va c hp hc a hf alt halt pa attrs nG gp hok => by
    cases h55 : va.getLsbD 55 with
    | false => exact hpageLow va c hp h55 hc a hf alt halt pa attrs nG gp hok
    | true =>
      have he := upper_e0pd hc h55 hrme he0pd
      exact False.elim (upper_alts_fault c _ a va he alt halt pa attrs nG gp hok)
  tablesProtected := tablesProtected_of_readDescDisjoint hrdd
  littleEndian := littleEndian_of_vhe_e0e hbe hnv2 hhost he0e

/-- Scoped sibling of `IsaWitness.Std.Release.OsMaintainedPremises` carrying
`ScopedDataMemoryBacked P` instead of universal `DataMemoryBacked`. -/
structure OsMaintainedPremisesOn (P : BitVec 64 → Prop) (s : State) : Prop where
  software : KernelMaintainedCfg s.regs
  debugOff : Debug.Off s
  catchQuiet : Exception.CatchQuiet s
  cycleReady : CycleReady s.regs
  syncCfg : UserView.CycleSynchronousEntryConfig s.regs
  memCfg : Mem.Store.MemPremises s
  pmuUserOff : PerfUserAccessOff s
  noStep : s.regs.PSTATE.SS = 0#1
  dataBacked : ScopedDataMemoryBacked P s

theorem OsMaintainedPremisesOn.ofOsMaintainedPremises {P : BitVec 64 → Prop} {s : State}
    (h : IsaWitness.Std.Release.OsMaintainedPremises s) : OsMaintainedPremisesOn P s where
  software := h.software
  debugOff := h.debugOff
  catchQuiet := h.catchQuiet
  cycleReady := h.cycleReady
  syncCfg := h.syncCfg
  memCfg := h.memCfg
  pmuUserOff := h.pmuUserOff
  noStep := h.noStep
  dataBacked := ScopedDataMemoryBacked.ofDataMemoryBacked h.dataBacked

theorem OsMaintainedPremisesOn.mono {P Q : BitVec 64 → Prop} {s : State}
    (hPQ : ∀ va, Q va → P va) (h : OsMaintainedPremisesOn P s) :
    OsMaintainedPremisesOn Q s where
  software := h.software
  debugOff := h.debugOff
  catchQuiet := h.catchQuiet
  cycleReady := h.cycleReady
  syncCfg := h.syncCfg
  memCfg := h.memCfg
  pmuUserOff := h.pmuUserOff
  noStep := h.noStep
  dataBacked := h.dataBacked.mono hPQ

/-- Fetch-walk backing over an arbitrary code VA predicate `Rx`. -/
def FetchBackedScope (Rx : BitVec 64 → Prop) (u : State) : Prop :=
  ∀ va, Rx va → ∀ c, Translate.cfgAt u va = some c →
    ∀ a ∈ (Translate.translate c (Translate.memOf u)
      { fetch := true, read := true, write := false, aligned := true } va).reads,
    ∀ i, i < 8 → (u.mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false

end CertiFFI.Card.Bridge.Cycle
end
