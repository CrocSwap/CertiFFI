/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.RawWalk
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.LoadPath
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3DataAbort

public section
open IsaWitness.Std.SveV1.RegisterRelease
open CertiFFI.Card.Rules.Std.SveV1.StoreOutcome
open CertiFFI.Card.Rules.Std.SveV1.StoreTerminal
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength Ld1bBi Bytes
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem loadActivePost (a : Fields) (x : State)
    (safe : a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false)
    (post : let vl := (lengthAt x.regs).toNat
      ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (seed : AccessDescriptor),
        u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
        u.mem = x.mem → u.events = x.events → CycleExecReady u →
        let acc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed u.regs
        let m := (loadWalk a vl x.regs init data acc).run
        StoreOutcome m u ∧ StoreTerminal m u) :
    let vl := (lengthAt x.regs).toNat
    ∀ t : State, t.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
      t.mem = x.mem → t.events = x.events → t.tags = x.tags → CycleExecReady t →
      ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (acc : AccessDescriptor),
        u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
        u.mem = x.mem → u.events = x.events → CycleExecReady u →
        let m := (loadWalk a vl x.regs init data acc).run
        (finish a vl).run t = m u → StoreOutcome m u ∧ StoreTerminal m u := by
  intro vl t hr mem events _ phase u init data acc _ _ _ _ m eq
  have valid : a.rn.toNat ≠ 31 ∨ LdstKit.spBad t.regs = false := by
    rw [hr]
    exact safe
  obtain ⟨z, v, d, seed, fr, run⟩ := loadTransferCut a vl t valid
  have regs : z.regs = t.regs := congrArg (·.regs) fr
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs regs phase
  obtain ⟨out, term⟩ := post z v d seed (regs.trans hr)
    ((congrArg (·.mem) fr).trans mem) ((congrArg (·.events) fr).trans events) live
  let desc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed z.regs
  have same : m u = (loadWalk a vl x.regs v d desc).run z := by
    rw [← eq, run]
    unfold loadWalk desc
    rw [regs, hr]
    rfl
  exact ⟨out.move same, term.move same (fun _ => live.1.btt)⟩

theorem loadWalkRelease {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    (a : Fields) (eq : encode a = w) (sel : select w floor = some (.extra .ld1bBi))
    (x : State) (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      let vl := (lengthAt x.regs).toNat
      ∀ (u : State) (_ : BitVec vl) (_ : BitVec 8) (_ : AccessDescriptor),
        u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
        u.mem = x.mem → u.events = x.events → CycleExecReady u →
        DataMemoryBacked u ∧ Mem.Store.MemPremises u ∧ ExecInvW [] u u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 w
    active w floor .ld1bBi = true ∧
    WordResult (inventory IsaWitness.Forms.Impl.Forms.Sve.bytePrograms .ld1bBi) w x ∧
    StoreOutcome m x ∧ StoreTerminal m x := by
  apply loadBiQuery a eq sel x ready phase enc matched
  intro safe active
  apply loadActivePost a x safe
  intro vl u init data seed regs mem events live acc m
  obtain ⟨ram, memory, inv⟩ := walk active safe u init data seed regs mem events live
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  exact CertiFFI.Card.Rules.Std.SveV1.RegisterRelease.storeOutcome (loadRawWalk (pValue (pg a) n x.regs) (zt a) n
    (address a.imm4.toInt n (base a.rn x.regs)) data init acc rfl (.inl rfl)
    (.inl rfl) (.inl rfl) ⟨rfl, rfl, rfl, rfl, rfl⟩ ram inv memory).1

end CertiFFI.Card.Rules.Std.SveV1
