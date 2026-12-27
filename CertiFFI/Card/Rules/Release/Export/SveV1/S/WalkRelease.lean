/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.StorePath
import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Raw
public import IsaWitness.Release.Export.SveAbortExit
public import IsaWitness.Release.Export.SveV1.P.Selected
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3WriteP
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

open IsaWitness.Std.SveV1 (RegisterExit TerminalExit abortExit)
@[expose] public noncomputable section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.RegisterExit
open IsaWitness.Std.SveV1.RegisterRelease
open IsaWitness.Std.SveV1.TerminalExit
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Leak Leak.TypedMem
open IsaWitness.Std.Cycle.Proof.S3V2Surge IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false
open Bytes
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

attribute [local instance] stepSupplier

theorem storeWalkRelease {sX s : State} {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (width n : Nat) (addr : Int → BitVec 64) {acc : AccessDescriptor}
    (ram : DataMemoryBacked sX) (inv : ExecInvW [] sX s)
    (memory : Mem.Store.MemPremises sX)
    (kind : acc.acctype = .AccessType_SVE) (wr : acc.write = true)
    (el : acc.el = s.regs.PSTATE.EL ∨ acc.el = EL0)
    (ss : acc.ss = Mem.security0 s.regs ∨ acc.ss = .SS_NonSecure)
    (tx : acc.transactional = Mem.tmeFlag s.regs ∨ acc.transactional = false)
    (plain : acc.nonfault = false ∧ acc.firstfault = false ∧ acc.ls64 = false ∧
      acc.tagaccess = false ∧ acc.a32lsmd = false) :
    let res := (store mask src width n addr acc).run s
    RegisterExit res ∧ (∀ idx, TerminalExit s idx res) ∧
    ((∃ t, res = .ok () t ∧ t.regs = s.regs ∧ EventsPrefix s t) ∨
      ∃ t va, res = .error (.User (.Error_ExceptionTaken ())) t ∧
        EventsPrefix s t ∧ SveAbortTrace va acc s.regs t) := by
  intro res
  rcases storeRawAccess mask src width n addr ram inv memory kind wr el ss tx plain with
    ⟨t, ok, regs, log⟩ | ⟨t, va, err, log, trace, _⟩
  · have ready := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs
      regs inv.1.1.1
    exact ⟨.normal t ok ready, fun _ => .normal t ok (by rw [regs]; exact id),
      .inl ⟨t, ok, regs, log⟩⟩
  · obtain ⟨ready, kept, level⟩ := abortExit inv.1.1.1 inv.1.1.2.1 kind trace
    exact ⟨.taken t err ready, fun _ => .taken t err (fun _ => kept) level,
      .inr ⟨t, va, err, log, trace⟩⟩

theorem storeTransferRelease {p vl : Nat} (mask : BitVec p) (src : BitVec vl)
    (width n : Nat) (addr : Int → BitVec 64) (tag : Bool) (seed : AccessDescriptor)
    {s : State} (ram : DataMemoryBacked s) (memory : Mem.Store.MemPremises s)
    (inv : ExecInvW [] s s) :
    let acc := accSVEV2 .MemOp_STORE false true tag seed s.regs
    let res := (store mask src width n addr acc).run s
    RegisterExit res ∧ (∀ idx, TerminalExit s idx res) := by
  intro acc res
  have h := storeWalkRelease mask src width n addr (acc := acc) ram inv memory
    rfl rfl (.inl rfl) (.inl rfl) (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨h.1, h.2.1⟩

open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength St1bBi IsaWitness.Std.SveV1.St1bBi

theorem walkPost {s : State} {m : SailM Unit}
    (result : RegisterExit (m s) ∧ ∀ idx, TerminalExit s idx (m s)) :
    StoreOutcome m s ∧ StoreTerminal m s := by
  have terminal := result.2 0
  obtain ⟨⟨safe, see⟩, btt⟩ := IsaWitness.Std.SveV1.TerminalExit.release (m := m) terminal
  exact _root_.CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome ⟨result.1, terminal, safe, see, btt⟩

theorem storeBiFromVisits {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .st1bBi))
    (x : State) (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (visit : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      Mask.anyActive (pValue (pg a)
        (Sail.Int.toNatChecked (Int.ediv (lengthAt x.regs).toNat 8)) x.regs) (width a) = true →
      ∀ u : State, u.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs →
        u.mem = x.mem → u.events = x.events → CycleExecReady u →
        DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧ ExecInvW [] u u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .st1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .st1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  apply storeBiQuery a eq sel x ready phase enc matched
  intro safe enabled u seed regs mem events live
  have on : Mask.anyActive (pValue (pg a)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt x.regs).toNat 8)) x.regs) (width a) = true := by
    simpa [idleMask] using enabled
  obtain ⟨ram, memory, inv⟩ := visit safe on u regs mem events live
  let vl := (lengthAt x.regs).toNat
  have post := storeTransferRelease
    (pValue (pg a) (Sail.Int.toNatChecked (Int.ediv vl 8)) x.regs)
    (zValue (zt a) vl x.regs) (width a) (lanes a vl)
    (address a.imm4.toInt (lanes a vl) (base a.rn x.regs)) (a.rn.toNat != 31) seed ram memory inv
  rw [regs] at post
  exact walkPost post

end CertiFFI.Card.Rules.Std.SveV1
