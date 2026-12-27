/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.WriteReadyView
public import CertiFFI.Card.Rules.Release.TwoRun.TranslatePres
public import IsaWitness.ModelIface.Arch.Export.C3

/-!
# [X] `Release.Export.WriteReadyViewAF`: `store_writeReady` without `hnu` (Doug D2169)

Drops the page-aging / no-fetch-update hypothesis `hnu` from `WriteReadyView.store_writeReady`:
* `el0Write?_of_afOnly_fetch`: an EL0-writable VA stays EL0-writable after any fetch-walk hardware
  AF update (`applyUpdate c.ee s.mem alt.update` with `alt ∈ (translate c (memOf s) fetchAccess
  va₀).alts`), via `TwoRunTranslatePres.afOnlyFlagStep_applyUpdate` +
  `translate_okResult_keep_of_afOnly` and `C3.cfgAtSharedWalkControls`.
* `store_writeReady_af`: exact same conclusion as `WriteReadyView.store_writeReady`, without `hnu`.
-/

open IsaWitness.Release.Export.FlagSteps (rawMemOf)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView.AccScope
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.WriteReadyView
open CertiFFI.Card.Rules.Release.TwoRun
namespace CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
open Sail ArmFull
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun CertiFFI.Card.Rules.Release.Export.WriteReadyView
set_option autoImplicit false

/-- An EL0-writable VA at `s` stays EL0-writable at `u` whenever `cfgAt u = cfgAt s` and `u.mem`
is obtained from `s.mem` by a fetch-walk hardware AF update (`applyUpdate c.ee s.mem alt.update`).
No `hnu` (`alt.update = none`) hypothesis is needed. -/
theorem el0Write?_of_afOnly_fetch
    {s u : State} {va₀ : BitVec 64} {c : Translate.Cfg} {alt : Translate.Alt}
    (hc₀ : cfgAt s va₀ = some c)
    (halt : alt ∈ (translate c (memOf s) fetchAccess va₀).alts)
    (hcfg : ∀ q, cfgAt u q = cfgAt s q)
    (hmem : u.mem = applyUpdate c.ee s.mem alt.update)
    {x : BitVec 64} (hw : (el0Write? s x).isSome) :
    (el0Write? u x).isSome := by
  have haf : AFOnlyFlagStep c.ee s.mem u.mem := by
    rw [hmem]
    exact afOnlyFlagStep_applyUpdate halt rfl
  rcases hcx : cfgAt s x with _ | c'
  · unfold el0Write? at hw; simp [hcx] at hw
  have hcux : cfgAt u x = some c' := (hcfg x).trans hcx
  rcases hok : okResult (translate c' (memOf s)
      { fetch := false, read := false, write := true, aligned := true } x) with _ | ⟨pa, upd₁⟩
  · unfold el0Write? at hw; simp [hcx, hok] at hw
  obtain ⟨-, hee, -, -⟩ := IsaWitness.Export.C3.cfgAtSharedWalkControls s va₀ x c c' hc₀ hcx
  have haf' : AFOnlyFlagStep c'.ee s.mem u.mem := hee ▸ haf
  obtain ⟨⟨upd₂, hok₂, -⟩, -⟩ := translate_okResult_keep_of_afOnly c' haf'
    { fetch := false, read := false, write := true, aligned := true } x hok
  unfold el0Write?
  rw [hcux]; simp only [Option.bind_eq_bind, Option.bind_some]
  change (okResult (translate c' (rawMemOf u.mem)
    { fetch := false, read := false, write := true, aligned := true } x)).isSome = true
  rw [hok₂]; rfl

/-- **`store_writeReady` without `hnu`** (Doug D2169): at every post-prefix state `st` reached
from a card start `H : S3HypFullG` via `ReachExec`, an aligned EL0-writable target range satisfies
`WriteReady` even when the fetch walk performs a hardware AF (`0 → 1`) descriptor update. -/
theorem store_writeReady_af [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    {canon inv : InventoryWitnesses} {s sF s0 st : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : ArmFull.__InstrEnc × BitVec 32} {w : BitVec 32} {see : Int}
    (H : S3HypFullG canon inv s c acc) (reach : ReachExec s sF s0 drawn w)
    (hr : st.regs = Register.SEE.set see s0.regs) (hm : st.mem = s0.mem)
    {va : BitVec 64} {n : Nat} (hw : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome)
    (hal : isAligned va n = true) (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    {pair : Bool} (hpair : pair = true → n = 8 ∨ n = 16)
    (hlow : va.toNat + n ≤ 2 ^ 55) (tc : Bool) (D : AccessDescriptor) :
    IsaWitness.Std.Leak.WriteReady st va
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D st.regs) n pair false := by
  let U : State := { s0 with regs := Register.SEE.set see s0.regs }
  have hrU : st.regs = U.regs := hr
  have hmU : st.mem = U.mem := hm
  obtain ⟨bu, mu, eu, -, -⟩ := IsaWitness.Release.Export.SvebM1b.site_mem see H reach
  obtain ⟨-, cfg, alt, ha, hm0⟩ :=
    IsaWitness.Std.SveV1.fetchTaken hCL hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach
  have hfa : accessOf acc true = fetchAccess :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc
  have halt : alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts := hfa ▸ ha
  have hc₀ : cfgAt s s.regs._PC = some c := by
    rcases H.tr with ⟨hIn, _, _⟩ | ⟨_, _, hIn, _⟩ <;> exact hIn.cfg
  have cU : ∀ q, cfgAt U q = cfgAt s q := fun q =>
    (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt s0 see q).trans (cfg q)
  have hwU : ∀ i < n, (el0Write? U (va + BitVec.ofNat 64 i)).isSome := fun i hi =>
    el0Write?_of_afOnly_fetch hc₀ halt cU hm0 (hw i hi)
  have hNonSec : IsaWitness.Std.UserView.NonSecureCycle U.regs := eu.1.1.1.2
  have hTme : featureAt U.regs .FEAT_TME = false := eu.1.1.2.1.1.2.1
  have hss : Mem.security0 U.regs = SecurityState.SS_NonSecure := by
    have h1 := hNonSec.1
    have h2 := hNonSec.2.1
    have h3 := hNonSec.2.2
    unfold Mem.security0
    rw [h1, h2, h3]
    rfl
  have htme : Mem.tmeFlag U.regs = false := by simp [Mem.tmeFlag, hTme]
  have A := dataStoreAcc_accGPR0 tc D U.regs
  have S := accScope_accGPR0 tc D U.regs hss htme
  have M :
      IsaWitness.Release.Export.ReadReadyView.MachineScope U
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tc D U.regs) := by
    obtain ⟨c1, sc⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu va _
      S.el0 S.nonsecure S.kind S.plain
    refine ⟨?_, sc.execEL0, sc.aarch64, sc.aa64el0, sc.noA32, sc.curSS, sc.noSPE, sc.debugQuiet⟩
    intro x c' hc'
    obtain ⟨c2, sc2⟩ := IsaWitness.Std.Cycle.Proof.S3V2Surge.inScope_of_execInvW' bu eu x _
      S.el0 S.nonsecure S.kind S.plain
    rw [sc2.cfg] at hc'
    cases hc'
    exact sc2.s1on
  have R := writeReady_of_view (pair := pair) (hi := false) bu mu A S M hwU hal size
    (fun h => ⟨hpair h, rfl⟩) hlow
  rw [hrU]
  exact writeReady_congr hrU hmU R

end CertiFFI.Card.Rules.Release.Export.WriteReadyViewAF
