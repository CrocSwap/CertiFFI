/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.ReadReadyView
public import IsaWitness.Release.Export.ReadCondition
public import IsaWitness.Release.Export.ReadPlan
public import IsaWitness.Release.Interface.NormalLeaf
public import IsaWitness.Release.Export.UserReadFlat
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView
public import IsaWitness.ModelIface.Arch.Export.S3Straddle

/-!
# `Release.Export.ReadReadyView`: the statement of `readReady_of_view` (M1b B1b-2)

`ReadReady s va acc n pair` (the premise of the flat-read contract `flatRead`) from view-level and
configuration facts, every one a function of `(s.regs, s.mem)` only:

* `AccScope acc`: the descriptor is an EL0, Non-secure, plain GPR/SIMD data access;
* `MachineScope s acc`: the state part of `InScope` (EL0 in AArch64, no AArch32 above, no SPE,
  debug quiet, stage 1 enabled for every configuration, current security state is `acc.ss`);
* `ReadDescDisjoint s`: no EL0-readable physical byte lies in a walked descriptor (the
  page-table invariant required by the read and store lemmas);
* `DataMemoryBacked s`, `MemPremises s`, `DataLoadAcc acc`;
* the bytes are EL0-readable: `∀ i < n, (el0ReadByte? s (va + i)).isSome`;
* an unaligned access also needs `UnalignedReadOk` per byte: the EL0 unaligned data read
  translates (Normal memory; an unaligned access to a Device page takes an alignment fault, so
  `readPlan` fails there although `el0ReadByte?`, an aligned translation, succeeds);
* size, pair size, ordered ⇒ aligned, and `va.toNat + n ≤ 2 ^ 55` (no wrap, and every byte in
  the lower VA range, so one configuration covers all of them). Top-byte-tagged pointers (TBI,
  bits 56..63 nonzero) are out of scope; a card untags first.

`ReadReadyOfView` is the theorem's statement as a `Prop`, so a consumer can take it as a named
hypothesis before the proof lands.
-/

open IsaWitness.Release.Export.ReadReadyView (AccScope)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.ReadReadyView
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
set_option autoImplicit false

/-- The EL0 GPR load descriptor is a data load, whatever descriptor `D` the model draws. -/
theorem dataLoadAcc_accGPR0 (D : AccessDescriptor) (r : Regs) :
    DataLoadAcc (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨Or.inl rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The EL0 GPR load descriptor is in scope, whatever descriptor `D` the model draws, when the EL0
security state is Non-secure and no transaction is open (both functions of the registers). -/
theorem accScope_accGPR0 (D : AccessDescriptor) (r : Regs)
    (hss : Mem.security0 r = SecurityState.SS_NonSecure) (htme : Mem.tmeFlag r = false) :
    AccScope (Mem.accGPR0 .MemOp_LOAD false false true D r) :=
  ⟨rfl, hss, Or.inl rfl, htme, rfl, rfl, rfl, rfl, rfl⟩

/-! ## P3: the plan's side conditions -/

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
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

/-! ## P2: the read plan from the view -/

/-! ## P3: PlanOk -/

/-! ## P4: per-byte scope, and the assembly -/

end

/-! ## Transport: the same registers and memory -/

section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hBE : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
variable [hSU : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
variable [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
variable [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

omit hBE hSU hSP in
/-- `ReadDescDisjoint` depends on the registers and memory only. -/
theorem readDescDisjoint_congr {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (h : ReadDescDisjoint s) : ReadDescDisjoint t := by
  have hcfg : ∀ x, cfgAt t x = cfgAt s x := fun x => hFT.cfgAt_regs_only s t x hr
  have hmem : memOf t = memOf s := by unfold memOf; rw [hm]
  intro x y c pa hc hpa a ha i hi
  rw [hcfg] at hc
  have hpa' : el0ReadPA? s x = some pa := by simpa only [el0ReadPA?, hcfg, hmem] using hpa
  rw [hmem] at ha
  exact h x y c pa hc hpa' a ha i hi

end

/-! ## The Normal-memory bridge for `UnalignedReadOk` -/

end CertiFFI.Card.Rules.Release.Export.ReadReadyView
