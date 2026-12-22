/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.TypedQuantities
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Call
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Walk
public import IsaWitness.ModelIface.Arch.Export.SveV1.L.Fault
public import IsaWitness.ModelIface.Step.Export.SveV1.M

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

  [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]

theorem byteWalkPrefix {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScopeV2 s va acc c)
    (kind : acc.acctype = .AccessType_SVE)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (u : State)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) :
    ∃ ad m, AArch64_TranslateAddress va acc true 1 u = .ok ad m ∧
      EventsPrefix u m ∧ m.regs = s.regs ∧
      (∀ t : State, t.regs = s.regs → t.mem = m.mem → ExecInvW W sX t ∧ t.regs = s.regs) ∧
      (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) ∧
      (IsFault ad = false →
        Translate.isMMIO ad.paddress.address.toNat = false ∧
        ∃ v, m.mem.get? ad.paddress.address.toNat = some v) := by
  have hu : InScopeV2 u va acc c := (byteScope kind).mpr
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      ((byteScope kind).mp scope) hr hm)
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  obtain ⟨ad, m, run, alt, halt, evs, agree, frame, _, fault⟩ :=
    Exception.translateAddress_with_fault_shapeV2 hu true 1
  have base : leafBase acc (translate c (memOf u) (accessOf acc true) va) u = u := by
    unfold leafBase
    split <;> simp [regsAt, nf]
  rw [base] at frame
  rw [hmem] at halt
  refine ⟨ad, m, run, ⟨evs, frame.2.2.1⟩, frame.1.trans hr, ?_, fault, ?_⟩
  · intro t regs mem
    refine ⟨dc.execInvW_same_regs regs ?_ inv, regs⟩
    have ti := inv.1.1.2.2.2.2.2
    have cfg := (inv.1.1.2.2.2.2.1 va).symm.trans scope.cfg
    have h := mem.trans frame.2.1
    rw [hm] at h
    cases v : alt.update with
    | none => exact takenInv_congr' (e := s) (by rw [h, v]; rfl) rfl ti
    | some upd => exact takenInv_update_at' ti cfg halt v rfl (by rw [h, v])
  intro ok
  have result := agree.2
  cases outcome : alt.outcome with
  | fault k l =>
    rw [outcome] at result
    have status : ad.fault.statuscode = k.code := result.1
    unfold IsFault at ok
    rw [status] at ok
    cases k <;> contradiction
  | ok pa a ng gp =>
    rw [outcome] at result
    have addr : ad.paddress.address.toNat = pa := result.2.1
    have fetch : (accessOf acc true).fetch = false := nf
    have backed := quantityBacked_of_execInvW' ram inv scope.cfg fetch
      (n := 1) (.inl rfl) (quantity_of_byte va) alt halt pa a ng gp outcome
    rw [frame.2.1, hm, addr]
    exact ⟨backed.1 0 (by decide), Option.isSome_iff_exists.mp (backed.2.2 0 (by decide))⟩


theorem byteWalkControl {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScopeV2 s va acc c)
    (kind : acc.acctype = .AccessType_SVE)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (u : State)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) :
    ∃ ad m, AArch64_TranslateAddress va acc true 1 u = .ok ad m ∧
      m.regs = s.regs ∧
      (∀ t : State, t.regs = s.regs → t.mem = m.mem → ExecInvW W sX t ∧ t.regs = s.regs) ∧
      (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) ∧
      (IsFault ad = false →
        Translate.isMMIO ad.paddress.address.toNat = false ∧
        ∃ v, m.mem.get? ad.paddress.address.toNat = some v) := by
  obtain ⟨ad, m, run, _, rest⟩ := byteWalkPrefix scope kind ram inv u hr hm
  exact ⟨ad, m, run, rest⟩

theorem loadBytePrefix [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {W : Footprint} {sX s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    (∃ v t, Mem_read va 1 acc s = .ok v t ∧ EventsPrefix s t ∧
      ExecInvW W sX t ∧ t.regs = s.regs) ∨
    (∃ t, Mem_read va 1 acc s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ SveAbortTrace va acc s.regs t ∧
        Register.SPESampleInFlight.get t.regs = false) := by
  obtain ⟨u, fr, eq⟩ := loadCall s va acc (memPremises_of_execInvW' ram inv memory).lse2
  have iu : ExecInvW W sX u := readSame fr.1 fr.2.1 rfl inv
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram iu
  have mem := memPremises_of_execInvW' ram iu memory
  rw [eq]
  have pre : EventsPrefix s u := EventsPrefix.of_eq fr.2.2.1
  rcases loadSingleControlLog (va := va) (fun t => ExecInvW W sX t ∧ t.regs = u.regs)
      True iu.1.1 kind mem.lse2 mem.noMTE2 scope.noSPE
      (by
        intro a hr hm
        obtain ⟨ad, m, tr, log, rest⟩ := byteWalkPrefix scope kind ram iu a hr hm
        exact ⟨ad, m, tr, fun _ => log, rest⟩) with
    ⟨v, m, run, ep, im, regs⟩ | ⟨t, run, ep, trace, idle⟩
  · have user := im.1.1.1.1.user
    have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
    have last := sp.frame_bigEndState m
    left
    simp only [bind, EStateM.bind, run, be.bigEndian_run' _ nv m
      ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩, pure, EStateM.pure]
    exact ⟨_, _, rfl, (pre.trans (ep trivial)).trans (EventsPrefix.of_eq last.2.2.1),
      readSame last.1 last.2.1 rfl im, last.1.trans (regs.trans fr.1)⟩
  · rw [fr.1] at trace
    right
    exact ⟨t, by simp only [bind, EStateM.bind, run], pre.trans (ep trivial), trace, idle⟩

theorem loadByteControl [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {W : Footprint} {sX s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (kind : acc.acctype = .AccessType_SVE)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    (∃ v t, Mem_read va 1 acc s = .ok v t ∧ ExecInvW W sX t ∧ t.regs = s.regs) ∨
    (∃ t, Mem_read va 1 acc s = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false) := by
  rcases loadBytePrefix (va := va) kind el ns plain ram inv memory with
    ⟨v, t, ok, _, post⟩ | ⟨t, bad, _, post⟩
  · exact .inl ⟨v, t, ok, post⟩
  · exact .inr ⟨t, bad, post⟩

end CertiFFI.Card.Rules.Std.SveV1
