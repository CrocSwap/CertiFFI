/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUView

/-!
# `Release.Export.LineCert.LdstUViewN`: a load's value from the EL0 bytes, any width and sign

The width- and sign-generic form of `LdstUView` (D2286 Ph1 A2). The bytes are given at the
model's own load width `dbytes dsz * 8` and the value is `loadVal dsz regsz sg` of them, so one
lemma covers LDR X/W, LDRB/LDRH (zero-extend) and LDRSB/LDRSH into W or X and LDRSW
(sign-extend); `KitLoad.loadVal_{x,w}_{zx,sx}` give each instance's value in plain `BitVec` terms.

* `loadBinds_of_view_n`: base `X[Rn]` (`LineCert.LdstU`);
* `loadBindsB_of_view_n`: any base, `SP_EL0` for `Rn = 31` (`LineCert.LdstUB`).
-/

@[expose] public section
open IsaWitness.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

section LdstUViewN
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
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32) (Site : Nat → State → Prop)


/-- **A load's value from the EL0 bytes, any width and sign**, base `X[Rn]`. -/
theorem loadBinds_of_view_n (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses} {u : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypFullG canon inv u c acc)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u) (w : BitVec 32) (see : Int)
    (dsz regsz : Nat) (sg : Bool) (Rn : BitVec 5) (off : BitVec 64)
    (d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8))
    (hal : isAligned (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (hb : ∀ i < IsaWitness.Forms.Impl.LdstKit.dbytes dsz, el0ReadByte? u
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off + BitVec.ofNat 64 i) =
        some (d.extractLsb' (8 * i) 8)) :
    loadBinds w see dsz regsz sg Rn off
      (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth d)) u := by
  intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
  obtain ⟨rd, dis, hg⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
  have hg0 : s0.regs.gpr = u.regs.gpr := by rw [← hg, hr]; rfl
  have hbase : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64; rw [hg0]
  rw [hbase] at hp
  have hrd : ∀ i < IsaWitness.Forms.Impl.LdstKit.dbytes dsz, el0ReadByte? st
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off + BitVec.ofNat 64 i) =
        some (d.extractLsb' (8 * i) 8) :=
    fun i hi => by rw [rd]; exact hb i hi
  have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
    (fun h => by rw [hal] at h; cases h)
  have hv : v = d := IsaWitness.Release.Export.SvebM1b.eq_of_bytes fun i hi =>
    Option.some.inj ((pv i hi).symm.trans (hrd i hi))
  rw [hv]

/-- **A load's value from the EL0 bytes, any width and sign**, any base (`SP_EL0`
for `Rn = 31`). -/
theorem loadBindsB_of_view_n (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses} {u : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypFullG canon inv u c acc)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u) (w : BitVec 32) (see : Int)
    (dsz regsz : Nat) (sg : Bool) (Rn : BitVec 5) (off : BitVec 64)
    (d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8))
    (hal : isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off)
      (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (hb : ∀ i < IsaWitness.Forms.Impl.LdstKit.dbytes dsz, el0ReadByte? u
      (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off + BitVec.ofNat 64 i) =
        some (d.extractLsb' (8 * i) 8)) :
    loadBindsB w see dsz regsz sg Rn off
      (IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth d)) u := by
  intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
  obtain ⟨rd, dis, hg⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
  have hg0 : s0.regs.gpr = u.regs.gpr := by rw [← hg, hr]; rfl
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach).2.2.2.1
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg0 hsp] at hp
  have hrd : ∀ i < IsaWitness.Forms.Impl.LdstKit.dbytes dsz, el0ReadByte? st
      (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off + BitVec.ofNat 64 i) =
        some (d.extractLsb' (8 * i) 8) :=
    fun i hi => by rw [rd]; exact hb i hi
  have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
    (fun h => by rw [hal] at h; cases h)
  have hv : v = d := IsaWitness.Release.Export.SvebM1b.eq_of_bytes fun i hi =>
    Option.some.inj ((pv i hi).symm.trans (hrd i hi))
  rw [hv]

end LdstUViewN
end CertiFFI.Card.Rules.Release.Export.LineCert
