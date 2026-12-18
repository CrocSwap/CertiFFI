/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Call
public import IsaWitness.ModelIface.Arch.Export.SveV1.L.Fault

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
variable [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

variable [dc : IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]

variable [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]

theorem storeByteOutcome {W : Footprint} {sX s : State}
    {va : BitVec 64} {acc : AccessDescriptor} (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) :
    (∃ t, Mem_set va 1 acc v s = .ok () t) ∨
    ∃ t, Mem_set va 1 acc v s = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
      SveAbortTrace va acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false ∧
      ∃ c alt, cfgAt sX va = some c ∧
        alt ∈ (translate c (memOf s) (accessOf acc true) va).alts ∧
        t.mem = applyUpdate c.ee s.mem alt.update := by
  have user := inv.1.1.1.1.user
  have nv : (acc.acctype == AccessType.AccessType_NV2) = false := by rw [kind]; rfl
  obtain ⟨u, fr, eq⟩ := storeCall s va acc v kind
    ⟨user.el0, user.aarch64, user.noAArch32Above, user.aa64el0⟩
    (bigEndian_false_of_execInvW' ram inv _ nv) (memPremises_of_execInvW' ram inv memory).lse2
  rw [eq]
  have iu : ExecInvW W sX u := readSame fr.1 fr.2.1 rfl inv
  obtain ⟨c, scope⟩ := byteAccessScope (va := va) kind el ns plain ram iu
  obtain ⟨ad, m, tr, alt, halt, evs, _, frame, _, shape⟩ :=
    Exception.translateAddress_with_fault_shapeV2 scope true 1
  have ctrl := readControls ram iu host
  obtain ⟨pre, quiet, good⟩ :=
    byteWalkTrace scope kind (.inr wr) ram iu wb ctrl true u m ad rfl rfl tr
  have nf : (acc.acctype == AccessType.AccessType_IFETCH) = false := by rw [kind]; rfl
  have base : leafBase acc (translate c (memOf u) (accessOf acc true) va) u = u := by
    unfold leafBase
    split <;> simp [regsAt, nf]
  rw [base] at frame
  have mem := memPremises_of_execInvW' ram iu memory
  rcases storeSingleOutcome v kind mem.lse2 mem.noMTE2 iu.1.1.2.1.1.2.1 scope.noSPE
      tr frame.1 good with ok | ⟨fail, forward⟩
  · exact .inl ok
  obtain ⟨hs, ha⟩ := shape fail
  obtain ⟨t, ab, log, mt, trace, idle⟩ :=
    byteAbortEntry inv.1.1 (va := va) kind (frame.1.trans fr.1) hs ha
  have suffix : t.events.toList = m.events.toList ++ [.takeException (some ad.fault)] := by
    simp [log]
  have post := EventsPrefix.of_append (s := m) (t := t) suffix
  have pref := (EventsPrefix.of_eq fr.2.2.1).trans pre
  refine .inr ⟨t, forward _ _ ab, pref.trans post, ?_, trace, idle, c, alt,
    (iu.1.1.2.2.2.2.1 va).symm.trans scope.cfg, ?_, ?_⟩
  · rw [pref.eventDelta_append post, dataVATraceV3_append,
      show eventDelta s m = eventDelta u m by simp [eventDelta, fr.2.2.1], quiet,
      eventDelta_of_append (s := m) (t := t) suffix]
    rfl
  · rwa [show memOf s = memOf u by unfold memOf; rw [fr.2.1]]
  · rw [mt, frame.2.1, fr.2.1]

end CertiFFI.Card.Rules.Std.SveV1
