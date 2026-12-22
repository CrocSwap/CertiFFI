/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.TraceBind
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Walk
public import IsaWitness.Release.Export.UserReadGates

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

/-- The single byte preserves the execution invariant even when the walk
changes an access flag or a dirty bit. -/
theorem loadSingleInv {W : Footprint} {sX s t : State}
    {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 8} {c : Cfg}
    (kind : acc.acctype = .AccessType_SVE) (rd : acc.read = true)
    (scope : InScopeV2 s va acc c)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : AArch64_MemSingle_read__1 va 1 acc true false s = .ok v t) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] := by
  have ctrl := readControls ram inv host
  obtain ⟨p, q, u, m, ad, tr, _, mem, _, fr, regs⟩ :=
    loadSingleResultFrame IsaWitness.ModelIface.Arch.readCtrlAfterWalk va acc true false s t v
      kind (memPremises_of_execInvW' ram inv memory).noMTE2 inv.1.1.2.1.1.2.1 scope.noSPE
      (fun u m ad hr hm h ok => by
        obtain ⟨pre, quiet, good⟩ := byteWalkTrace scope kind (.inl rd) ram inv wb ctrl true
          u m ad hr hm h
        exact ⟨pre, quiet, good ok⟩) run
  have hu : InScopeV2 u va acc c := (byteScope kind).mpr
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      ((byteScope kind).mp scope) fr.1 fr.2.1)
  obtain ⟨_, _, eq, alt, halt, evs, _, frame, _⟩ :=
    Translate.Proof.translateAddressV2 hu hu.kind true 1
  rw [tr] at eq
  cases eq
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
  have base : leafBase acc (translate c (memOf u) (accessOf acc true) va) u = u := by
    unfold leafBase
    split <;> simp [regsAt, nf]
  rw [base] at frame
  have hr := regs.trans (frame.1.trans fr.1)
  refine ⟨dc.execInvW_same_regs hr ?_ inv, hr, p, q⟩
  have ti := inv.1.1.2.2.2.2.2
  have cfg := (inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg
  have hm := mem.trans frame.2.1
  rw [fr.2.1] at hm
  rw [show memOf u = memOf s by unfold memOf; rw [fr.2.1]] at halt
  cases h : alt.update with
  | none => exact takenInv_congr' (e := s) (by rw [hm, h]; rfl) rfl ti
  | some upd => exact takenInv_update_at' ti cfg halt h rfl (by rw [hm, h])

theorem loadByteTrace [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec 8}
    (kind : acc.acctype = .AccessType_SVE) (rd : acc.read = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : Mem_read va 1 acc s = .ok v t) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] := by
  obtain ⟨u, fr, eq⟩ := loadCall s va acc (memPremises_of_execInvW' ram inv memory).lse2
  rw [eq] at run
  obtain ⟨value, m, single, tail⟩ := bind_ok_elim run
  have iu : ExecInvW W sX u := readSame fr.1 fr.2.1 rfl inv
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram iu
  obtain ⟨im, regs, p, log⟩ := loadSingleInv kind rd scope ram iu memory wb host single
  obtain ⟨big, z, endRun, finish⟩ := bind_ok_elim tail
  obtain ⟨_, rfl⟩ := pure_ok_elim finish
  have user := im.1.1.1.1.user
  have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
  rw [be.bigEndian_run' _ nv m ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩]
    at endRun
  cases endRun
  have last := sp.frame_bigEndState m
  exact ⟨readSame last.1 last.2.1 rfl im, last.1.trans (regs.trans fr.1),
    ((EventsPrefix.of_eq fr.2.2.1).trans p).trans (EventsPrefix.of_eq last.2.2.1),
    by simpa only [eventDelta, last.2.2.1, fr.2.2.1] using log⟩

end CertiFFI.Card.Rules.Std.SveV1
