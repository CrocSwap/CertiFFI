/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstU
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUB
public import CertiFFI.Card.Rules.Release.Export.KitLoadVal
/-!
# `Release.Export.LineCert.LdstUView`: a load's value from the EL0 bytes (D2309 Ph3 input)

`loadBinds` / `loadBindsB` from the EL0 read view at the site state `u`: if the 8 bytes at
`X[Rn] + off` (resp. `baseVal Rn + off`, `SP_EL0` for `Rn = 31`) read as the little-endian bytes
of `val`, the address is 8-aligned and `u`'s reads are separated from its descriptors, every
planned read at every reachable executing state loads `val` (64-bit, zero-extended: `LDR Xt`).
The generic form of the generated witnesses' `bindL`; concurrency's heap mirror consumes it.

* `loadBinds_of_view`: base `X[Rn]` (`LineCert.LdstU`);
* `loadBindsB_of_view`: any base (`LineCert.LdstUB`);
* `loadBinds_of_view_w`, `loadBindsB_of_view_w`: `LDR Wt` (32-bit, zero-extended).
-/
@[expose] public section
open IsaWitness.Release.Export.KitLdpPost
open CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

section LdstUView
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


/-- **A load's value from the EL0 bytes**, base `X[Rn]`. -/
theorem loadBinds_of_view (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses} {u : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypFullG canon inv u c acc)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u) (w : BitVec 32) (see : Int)
    (Rn : BitVec 5) (off val : BitVec 64)
    (hal : isAligned (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off) 8 = true)
    (hb : ∀ i < 8, el0ReadByte? u
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off + BitVec.ofNat 64 i) =
        some (val.extractLsb' (8 * i) 8)) :
    loadBinds w see 64 64 false Rn off val u := by
  intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
  obtain ⟨rd, dis, hg⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
  have hg0 : s0.regs.gpr = u.regs.gpr := by rw [← hg, hr]; rfl
  have hbase : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64; rw [hg0]
  rw [hbase] at hp
  have hrd : ∀ i < 8, el0ReadByte? st
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off + BitVec.ofNat 64 i) =
        some (val.extractLsb' (8 * i) 8) := fun i hi => by rw [rd]; exact hb i hi
  have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
    (fun h => by
      have h8 : isAligned (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off) 8 =
        false := h
      rw [hal] at h8; cases h8)
  have hv : v = val := IsaWitness.Release.Export.SvebM1b.eq_of_bytes fun i hi => by
    have hi8 : i < 8 := hi
    exact Option.some.inj ((pv i hi8).symm.trans (hrd i hi8))
  apply BitVec.eq_of_toNat_eq
  rw [IsaWitness.Release.Export.KitLoad.loadVal_x_zx (by omega)]
  exact (IsaWitness.Release.Export.KitLoad.castWidth_toNat (m := 64) rfl v).trans (by rw [hv])

/-- **A load's value from the EL0 bytes**, any base (`SP_EL0` for `Rn = 31`). -/
theorem loadBindsB_of_view (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses} {u : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypFullG canon inv u c acc)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u) (w : BitVec 32) (see : Int)
    (Rn : BitVec 5) (off val : BitVec 64)
    (hal : isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off) 8 = true)
    (hb : ∀ i < 8, el0ReadByte? u (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off + BitVec.ofNat 64 i) =
      some (val.extractLsb' (8 * i) 8)) :
    loadBindsB w see 64 64 false Rn off val u := by
  intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
  obtain ⟨rd, dis, hg⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
  have hg0 : s0.regs.gpr = u.regs.gpr := by rw [← hg, hr]; rfl
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach).2.2.2.1
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg0 hsp] at hp
  have hrd : ∀ i < 8, el0ReadByte? st (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off + BitVec.ofNat 64 i) =
      some (val.extractLsb' (8 * i) 8) := fun i hi => by rw [rd]; exact hb i hi
  have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
    (fun h => by
      have h8 : isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off) 8 = false := h
      rw [hal] at h8; cases h8)
  have hv : v = val := IsaWitness.Release.Export.SvebM1b.eq_of_bytes fun i hi => by
    have hi8 : i < 8 := hi
    exact Option.some.inj ((pv i hi8).symm.trans (hrd i hi8))
  apply BitVec.eq_of_toNat_eq
  rw [IsaWitness.Release.Export.KitLoad.loadVal_x_zx (by omega)]
  exact (IsaWitness.Release.Export.KitLoad.castWidth_toNat (m := 64) rfl v).trans (by rw [hv])

/-- **A 32-bit load's value from the EL0 bytes**, base `X[Rn]` (`LDR Wt`, zero-extended): the
four bytes at `X[Rn] + off` are those of `d`; the load gives `d` zero-extended. -/
theorem loadBinds_of_view_w (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses} {u : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypFullG canon inv u c acc)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u) (w : BitVec 32) (see : Int)
    (Rn : BitVec 5) (off : BitVec 64) (d : BitVec 32)
    (hal : isAligned (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off) 4 = true)
    (hb : ∀ i < 4, el0ReadByte? u
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off + BitVec.ofNat 64 i) =
        some (d.extractLsb' (8 * i) 8)) :
    loadBinds w see 32 32 false Rn off (d.zeroExtend 64) u := by
  intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
  obtain ⟨rd, dis, hg⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
  have hg0 : s0.regs.gpr = u.regs.gpr := by rw [← hg, hr]; rfl
  have hbase : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn s0.regs =
      IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64; rw [hg0]
  rw [hbase] at hp
  have hrd : ∀ i < 4, el0ReadByte? st
      (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off + BitVec.ofNat 64 i) =
        some (d.extractLsb' (8 * i) 8) := fun i hi => by rw [rd]; exact hb i hi
  have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
    (fun h => by
      have h4 : isAligned (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs + off) 4 =
        false := h
      rw [hal] at h4; cases h4)
  have hv : v = d := IsaWitness.Release.Export.SvebM1b.eq_of_bytes (n := 4) fun i hi => by
    have hi4 : i < 4 := hi
    exact Option.some.inj ((pv i hi4).symm.trans (hrd i hi4))
  apply BitVec.eq_of_toNat_eq
  rw [IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by omega)]
  exact (IsaWitness.Release.Export.KitLoad.castWidth_toNat (m := 32) rfl v).trans (by
    rw [hv]; simp only [BitVec.toNat_setWidth]; exact (Nat.mod_eq_of_lt (by omega)).symm)

/-- **A 32-bit load's value from the EL0 bytes**, any base (`SP_EL0` for `Rn = 31`). -/
theorem loadBindsB_of_view_w (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses} {u : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} (H : S3HypFullG canon inv u c acc)
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u) (w : BitVec 32) (see : Int)
    (Rn : BitVec 5) (off : BitVec 64) (d : BitVec 32)
    (hal : isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off) 4 = true)
    (hb : ∀ i < 4, el0ReadByte? u (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off + BitVec.ofNat 64 i) =
      some (d.extractLsb' (8 * i) 8)) :
    loadBindsB w see 32 32 false Rn off (d.zeroExtend 64) u := by
  intro s0 ⟨sF, drawn, reach⟩ st t1 v hr hm hp
  obtain ⟨rd, dis, hg⟩ := IsaWitness.Release.Export.SvebM1b.site_view hCL hS4 H reach sep hr hm
  have hg0 : s0.regs.gpr = u.regs.gpr := by rw [← hg, hr]; rfl
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach).2.2.2.1
  rw [IsaWitness.Release.Export.KitLdpPost.baseVal_congr Rn hg0 hsp] at hp
  have hrd : ∀ i < 4, el0ReadByte? st (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off + BitVec.ofNat 64 i) =
      some (d.extractLsb' (8 * i) 8) := fun i hi => by rw [rd]; exact hb i hi
  have pv := IsaWitness.Release.Export.SvebM1b.plannedRead_view hp dis (fun i hi => by rw [hrd i hi]; rfl)
    (fun h => by
      have h4 : isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal Rn u.regs + off) 4 = false := h
      rw [hal] at h4; cases h4)
  have hv : v = d := IsaWitness.Release.Export.SvebM1b.eq_of_bytes (n := 4) fun i hi => by
    have hi4 : i < 4 := hi
    exact Option.some.inj ((pv i hi4).symm.trans (hrd i hi4))
  apply BitVec.eq_of_toNat_eq
  rw [IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by omega)]
  exact (IsaWitness.Release.Export.KitLoad.castWidth_toNat (m := 32) rfl v).trans (by
    rw [hv]; simp only [BitVec.toNat_setWidth]; exact (Nat.mod_eq_of_lt (by omega)).symm)

end LdstUView
end CertiFFI.Card.Rules.Release.Export.LineCert
