/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreLocal
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchLocalDefs
public import IsaWitness.ModelIface.Arch.Export.ArchFacts
@[expose] public section
/-!
# `Release.TwoRun.CalleeSummary.Step.FetchLocal`: a store keeps other EL0 fetch translations

The fetch twin of `Mem.Store.storeLocality'_holds` (which covers data reads only). If the new
memory is the old one with leaf updates `us` applied (valid for `c`), except at keys `W`, and the
fetch walk of `x` reads no byte in `W`, then the EL0 fetch physical address of `x` is unchanged.
The leaf updates leave every walk's reads and output address unchanged
(`translate_after_updates`, any access), so no condition on them is needed.
-/
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
set_option autoImplicit false

/-- **Fetch locality of a store.** -/
theorem fetchPA_locality (s s' : State) (W : Nat → Prop) (us : List LeafUpdate) (x : BitVec 64)
    (c : Cfg) (hcfg : cfgAt s' x = cfgAt s x) (hv : ValidUpdates (memOf s) c us)
    (hmem : ∀ a, ¬ W a →
      s'.mem.get? a = (us.foldl (fun m u => applyUpdate c.ee m (some u)) s.mem).get? a)
    (hc : cfgAt s x = some c)
    (hreads : ∀ a ∈ (translate c (memOf s) fetchAcc x).reads, ∀ i < 8, ¬ W (a + i)) :
    el0FetchPA? s' x = el0FetchPA? s x := by
  have hmU : (fun a => (us.foldl (fun M u => applyUpdate c.ee M (some u)) s.mem).getD a 0) =
      applyUs c.ee (memOf s) us := memOf_fold c.ee us s.mem
  have hcfg' : cfgAt s' x = some c := hcfg.trans hc
  have hT : translate c (memOf s') fetchAcc x =
      translate c (applyUs c.ee (memOf s) us) fetchAcc x := by
    apply readSetLocal
    intro a ha i hi
    rw [(translate_after_updates c (memOf s) us hv fetchAcc x).1] at ha
    have hW := hreads a ha i hi
    show applyUs c.ee (memOf s) us (a + i) = s'.mem.getD (a + i) 0
    rw [← hmU]
    show (us.foldl (fun M u => applyUpdate c.ee M (some u)) s.mem).getD (a + i) 0 =
      s'.mem.getD (a + i) 0
    rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?]
    have := hmem (a + i) hW
    simp only [Std.ExtHashMap.get?_eq_getElem?] at this
    rw [this]
  have hfst : (okResult (translate c (memOf s') fetchAcc x)).map Prod.fst =
      (okResult (translate c (memOf s) fetchAcc x)).map Prod.fst := by
    rw [hT]; exact (translate_after_updates c (memOf s) us hv fetchAcc x).2
  unfold el0FetchPA?
  rw [hcfg', hc]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold fetchAcc at hfst
  revert hfst
  cases okResult (translate c (memOf s') _ x) <;> cases okResult (translate c (memOf s) _ x) <;>
    simp

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
