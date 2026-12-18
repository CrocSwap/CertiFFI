/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Finish
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Control
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Fault
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.UserView.Export.SveV1.V
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem Bytes LdstKit
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local instance] stepSupplier

theorem loadPass {W : Footprint} {sX s t : State} {p : BytePlan} {ids : List Nat}
    {acc : AccessDescriptor} (kind : acc.acctype = .AccessType_SVE) (rd : acc.read = true)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (fold : ByteFold (fun i u v => ∃ b, Mem_read (p.va i) 1 acc u = .ok b v)
      (fun _ _ _ => False) ids s t ids none) :
    ExecInvW W sX t ∧ t.regs = s.regs ∧ EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = p.rows false ids := by
  induction ids generalizing s with
  | nil =>
    cases fold
    refine ⟨inv, rfl, EventsPrefix.refl _, ?_⟩
    simp [eventDelta, BytePlan.rows, dataVATraceV3]
  | cons j js ih =>
    cases fold with
    | next run rest =>
      obtain ⟨_, run⟩ := run
      obtain ⟨mid, regs, pre, log⟩ := loadByteTrace kind rd el ns plain ram inv memory wb host run
      obtain ⟨last, hr, post, rows⟩ := ih mid rest
      refine ⟨last, hr.trans regs, pre.trans post, ?_⟩
      rw [pre.eventDelta_append post, dataVATraceV3_append, log, rows]
      rfl

def LoadExit (s : State) (p : BytePlan) (d : Fin 32) (acc : AccessDescriptor)
    (res : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  (∃ t, res = .ok () t ∧ EventsPrefix s t ∧
    dataVATraceV3 (eventDelta s t) = p.rows false p.lanes ∧
    t.regs.PSTATE = s.regs.PSTATE ∧
    Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs ∧
    ∀ i < p.vlBits / 8, i ∉ p.lanes → (t.regs._Z[d]).extractLsb' (8 * i) 8 = 0#8) ∨
  ∃ i t, res = .error (.User (.Error_ExceptionTaken ())) t ∧
    SveAbortTrace (p.va i) acc s.regs t ∧ Register.SPESampleInFlight.get t.regs = false ∧
    TransferFault dataVATraceV3 s t p false

theorem loadRunExit {W : Footprint} {sX s : State} {p : BytePlan} {d : Fin 32}
    {tag : Bool} {seed : AccessDescriptor} {res : EStateM.Result (Sail.Error exception) State Unit}
    (vl : p.vlBits = 128) (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (run : LoadRun p d (accSVEV2 .MemOp_LOAD false true tag seed s.regs) s res) :
    LoadExit s p d (accSVEV2 .MemOp_LOAD false true tag seed s.regs) res := by
  let acc := accSVEV2 .MemOp_LOAD false true tag seed s.regs
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' inv (acc := acc) (.inl rfl) (.inl rfl) (.inl rfl)
  have plain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  rcases run with ⟨u, z, fold, zero, ok⟩ | ⟨done, i, rest, u, e, t, cut, fold, last, bad⟩
  · obtain ⟨_, regs, pre, rows⟩ := loadPass (p := p) rfl rfl el ns plain ram inv memory wb host fold
    obtain ⟨t, b, wr, events, _, update⟩ := loadWrite d z u
    refine .inl ⟨t, ok.trans wr, pre.trans (EventsPrefix.of_eq events), ?_, ?_, ?_, ?_⟩
    · simpa only [eventDelta, events] using rows
    · rw [update, regs]; rfl
    · rw [update, regs]; rfl
    intro i hi inactive
    rw [update]
    change ((u.regs._Z.set d (SimdReg.updatedZValue u.regs._Z[d] z p.vlBits b))[d.val]).extractLsb'
      (8 * i) 8 = _
    rw [Vector.getElem_set_self]
    have low := SimdReg.updatedZValue_vlow u.regs._Z[d] z p.vlBits (by omega) b
    have eq := zero i hi inactive
    rw [← eq]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have bound : 8 * i + k < 128 := by omega
    have bit := congrArg (fun v : BitVec 128 => v.getLsbD (8 * i + k)) low
    simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk, bound] using bit
  obtain ⟨iu, regs, pre, rows⟩ := loadPass (p := p) rfl rfl el ns plain ram inv memory wb host fold
  change Mem_read (p.va i) 1 acc u = .error e t at last
  rcases loadByteControl (va := p.va i) rfl el ns plain ram iu memory with
    ⟨_, _, good, _⟩ | ⟨_, fault, trace, idle⟩
  · rw [good] at last
    cases last
  rw [fault] at last
  cases last
  rw [regs] at trace
  obtain ⟨_, _, _, post, empty⟩ := loadByteError rfl rfl el ns plain ram iu memory wb host fault
  obtain ⟨delta, log⟩ := pre.trans post
  refine .inr ⟨i, _, bad, trace, idle, .inr ⟨done, i, rest, cut, delta, log, ?_⟩⟩
  rw [← eventDelta_of_append log, pre.eventDelta_append post, dataVATraceV3_append,
    rows, empty, List.append_nil]


theorem loadFinishClosed {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31)
    (vl : SimdLength.lengthAt s.regs = 128)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) (wb : WBMap sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) :
    let p := planOf s w false imm
    let res := (loadFinish w imm p.vlBits).run s
    let rn := w.extractLsb' 5 5
    ∃ u seed, u = { s with choiceOcc := u.choiceOcc } ∧
      (LoadExit u p (w.extractLsb' 0 5).toFin
        (accSVEV2 .MemOp_LOAD false true (if imm then rn.toNat != 31 else true) seed s.regs)
        res ∨ (rn.toNat = 31 ∧ spBad s.regs = true ∧ res = AArch64_SPAlignmentFault () u)) := by
  obtain ⟨u, seed, same, run⟩ := loadFinishRun s w imm valid
  refine ⟨u, seed, same, ?_⟩
  rcases run with walk | fault
  · left
    have regs : u.regs = s.regs := congrArg (·.regs) same
    have iu : ExecInvW W sX u :=
      readSame regs (congrArg (·.mem) same) (congrArg (·.tags) same) inv
    have desc (tag : Bool) : accSVEV2 .MemOp_LOAD false true tag seed s.regs =
        accSVEV2 .MemOp_LOAD false true tag seed u.regs := by rw [regs]
    rw [desc] at walk ⊢
    exact loadRunExit (by change (SimdLength.lengthAt s.regs).toNat = 128; rw [vl]; rfl)
      ram iu memory wb host walk
  · exact .inr fault

end CertiFFI.Card.Rules.Std.SveV1
