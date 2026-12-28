/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.HeapLdpDefs

public import CertiFFI.Card.Rules.Release.Export.LineCert.Heap
public import CertiFFI.Card.Rules.Release.Export.LineCert.Ldp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild
public import IsaWitness.Release.Export.SvebCycleFrame

/-!
# `Release.Export.LineCert.HeapLdp`: an LDP word keeps the low-half EL0 view (D2286 Ph1 A6)

`ldp_lowView`: one user cycle from `Ready k` at an LDP (offset) index whose site also gives
read/descriptor separation keeps every EL0 byte read below bit 55 (`SvebCycleFrame.ldp_gprR`'s
read frame at any start, not just LineCertS3's `s0`). `MemOnly F P`: `P` depends only on the EL0
read view on `F` (no GPRs). `hstep_of_ldp`: such a `P` over low VAs crosses an LDP word, which
is the per-word heap obligation of `line_run_H` at a load.
Like `MemDep`, `MemOnly` is over the hardware view `el0ReadByte?` (residency on `F`); the
content-view (XC) variant follows D2376 V3b.
-/

open IsaWitness.Release.Export.S3Rebuild (next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (cfg_of_seeAgree kit_hend_of ldp_gprR)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
@[expose] public section

open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.SeeResetView
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release IsaWitness.Std.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Forms.Impl

namespace CertiFFI.Card.Rules.Release.Export.LineCert

set_option linter.unusedSectionVars false
set_option autoImplicit false

private theorem memDep_of_memOnly {F : BitVec 64 → Prop} {P : State → Prop} (h : MemOnly F P) :
    MemDep F P := fun s t hv _ => h s t hv

section HeapLdp
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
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
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **An LDP word keeps the low-half EL0 view**: `ldp_gprR`'s read frame at any start `s` with
`Ready k`, whose site gives the LDP site facts and read/descriptor separation. -/
private theorem ldp_lowView [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3Undef.Facts]
    (k : Nat) (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some Forms.LoadStore.LdpOffset.form)
    (hx : Forms.LoadStore.LdpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false) (hRn : x.Rn.toNat ≠ 31)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdp (words k) x lo hi u)
    (hsep : ∀ u, Site k u → IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k))
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) :
    ∀ va : BitVec 64, va.getLsbD 55 = false →
      Translate.el0ReadByte? t va = Translate.el0ReadByte? s va := by
  intro va h55
  obtain ⟨c, acc', sF, B⟩ := start_of_ready I hI inv words Site k s hR
  have hcfg := cfg_of_seeAgree (next_agree B hav hcyc)
  obtain ⟨c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS hcyc.1
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I hI
    hCL hS4 hP hClean hDraws H hcyc hel _ hf hcf x hx hsf hne hRn
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hRt hRt2 lo hi (hsl _ hsite) hend
    (hsep _ hsite) hcfg
  rw [hfr va h55]
  exact IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset s va

/-- **A view-only heap predicate over low VAs crosses an LDP word** (the per-word `hH` of
`line_run_H` at a load). -/
theorem hstep_of_ldp [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Step.StepFacts] [IsaWitness.ModelIface.Step.S3Undef.Facts]
    {F : BitVec 64 → Prop} {P : State → Prop} (hP' : MemOnly F P)
    (hlow : ∀ va, F va → va.getLsbD 55 = false)
    (k : Nat) (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64) (s t : State)
    (hcf : classifyForm (words k) = some Forms.LoadStore.LdpOffset.form)
    (hx : Forms.LoadStore.LdpOffset.encode x = words k)
    (hsf : x.sf = 1#1) (hne : Forms.LoadStore.LdpOffset.ovLDP x = false) (hRn : x.Rn.toNat ≠ 31)
    (hRt : x.Rt.toNat ≠ 31) (hRt2 : x.Rt2.toNat ≠ 31)
    (hsl : ∀ u, Site k u → siteLdp (words k) x lo hi u)
    (hsep : ∀ u, Site k u → IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k))
    (hR : Ready I hI (real := real) inv words Site k (seeReset s))
    (hcyc : UserCycle real inv s t) (hs : P s) : P t :=
  hP' s t (fun va hF => ldp_lowView I hI inv words Site hCL hS4 hP hClean hDraws k x lo hi s t
    hcf hx hsf hne hRn hRt hRt2 hsl hsep hav hR hcyc va (hlow va hF)) hs

end HeapLdp
end CertiFFI.Card.Rules.Release.Export.LineCert
