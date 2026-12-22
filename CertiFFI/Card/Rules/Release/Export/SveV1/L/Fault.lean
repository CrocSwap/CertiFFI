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
open Regime Leak Leak.TypedMem IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

theorem byteWalkOutcome {W : Footprint} {sX s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScopeV2 s va acc c)
    (kind : acc.acctype = .AccessType_SVE) (dir : acc.read = true ∨ acc.write = true)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s) (wb : WBMap sX)
    (ctrl : V3Scope.TScope s) (u : State)
    (hr : u.regs = s.regs) (hm : u.mem = s.mem) :
    ∃ ad m, AArch64_TranslateAddress va acc true 1 u = .ok ad m ∧
      m.regs = s.regs ∧ EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
      (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) ∧
      (IsFault ad = false → NormalWB ad.memattrs ∧
        Translate.isMMIO ad.paddress.address.toNat = false ∧
        ∃ v, m.mem.get? ad.paddress.address.toNat = some v) := by
  have hu : InScopeV2 u va acc c := (byteScope kind).mpr
    (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      ((byteScope kind).mp scope) hr hm)
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
  have hmem : memOf u = memOf s := by unfold memOf; rw [hm]
  obtain ⟨ad, m, run, alt, halt, evs, agree, frame, _, fault⟩ :=
    Exception.translateAddress_with_fault_shapeV2 hu true 1
  obtain ⟨pref, quiet, good⟩ := byteWalkTrace scope kind dir ram inv wb ctrl true u m ad hr hm run
  have base : leafBase acc (translate c (memOf u) (accessOf acc true) va) u = u := by
    unfold leafBase
    split <;> simp [regsAt, nf]
  rw [base] at frame
  refine ⟨ad, m, run, frame.1.trans hr, pref, quiet, fault, ?_⟩
  intro ok
  obtain ⟨normal, off⟩ := good ok
  refine ⟨normal, off, ?_⟩
  have result := agree.2
  rw [hmem] at halt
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
    exact Option.isSome_iff_exists.mp (backed.2.2 0 (by decide))


theorem loadByteError [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [be : IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3DcKit.Facts]
    {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor} {e : exception}
    (kind : acc.acctype = .AccessType_SVE) (rd : acc.read = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : Mem_read va 1 acc s = .error (.User e) t) :
    e = .Error_ExceptionTaken () ∧ SveAbortTrace va acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false ∧ EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨u, fr, eq⟩ := loadCall s va acc (memPremises_of_execInvW' ram inv memory).lse2
  rw [eq] at run
  have iu : ExecInvW W sX u := readSame fr.1 fr.2.1 rfl inv
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram iu
  cases single : AArch64_MemSingle_read__1 va 1 acc true false u with
  | ok v m =>
    obtain ⟨im, _⟩ := loadSingleInv kind rd scope ram iu memory wb host single
    have user := im.1.1.1.1.user
    have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
    rw [bind_okS single] at run
    rw [bind_okS (be.bigEndian_run' _ nv m
      ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩)] at run
    cases run
  | error err m =>
    simp only [bind, EStateM.bind, single] at run
    cases run
    have mem := memPremises_of_execInvW' ram iu memory
    obtain ⟨ex, trace, idle, pref, quiet⟩ :=
      loadSingleError iu.1.1 kind mem.lse2 mem.noMTE2 scope.noSPE
        (byteWalkOutcome scope kind (.inl rd) ram iu wb (readControls ram iu host)) single
    rw [fr.1] at trace
    exact ⟨ex, trace, idle, (EventsPrefix.of_eq fr.2.2.1).trans pref,
      by simpa only [eventDelta, fr.2.2.1] using quiet⟩

end CertiFFI.Card.Rules.Std.SveV1
