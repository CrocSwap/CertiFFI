/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.LoadPath
public import IsaWitness.Forms.Export.SveV1.B.Programs

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

section
open Ld1bBi

theorem loadBiExactTransfer {real : Type} [SailReal real] (a : Fields)
    (x : State) (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      let vl := (lengthAt x.regs).toNat
      ∀ t : State, t.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
        t.mem = x.mem → t.events = x.events → t.tags = x.tags → CycleExecReady t →
        ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (acc : AccessDescriptor),
          u.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
          u.mem = x.mem → u.events = x.events → CycleExecReady u →
          let m := (loadWalk a vl x.regs init data acc).run
          (finish a vl).run t = m u → StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (encode a)
    StoreOutcome m x ∧ StoreTerminal m x := by
  have sel : select (encode a) (some (-1)) = some (.extra .ld1bBi) :=
    selectIff.mpr ⟨encode_mask a, by decide⟩
  exact (loadBiQuery (real := real) a rfl sel x ready phase enc matched walk).2.2

theorem loadBiTransfer {real : Type} [SailReal real] (a : Fields)
    (x : State) (ready : Ready .ld1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      let vl := (lengthAt x.regs).toNat
      ∀ t : State, t.regs = Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs →
        CycleExecReady t →
        ∀ (u : State) (init : BitVec vl) (data : BitVec 8) (acc : AccessDescriptor),
          u.regs = t.regs →
          u.mem = t.mem → u.events = t.events → CycleExecReady u →
          let m := (loadWalk a vl x.regs init data acc).run
          (finish a vl).run t = m u → StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (encode a)
    StoreOutcome m x ∧ StoreTerminal m x := by
  have sel : select (encode a) (some (-1)) = some (.extra .ld1bBi) :=
    selectIff.mpr ⟨encode_mask a, by decide⟩
  exact (loadBiWalk (real := real) a rfl sel x ready phase enc matched walk).2.2

end

section
open St1bBi IsaWitness.Std.SveV1.St1bBi

theorem storeBiExactTransfer {real : Type} [SailReal real] (a : Fields)
    (x : State) (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      ∀ (u : State) (seed : AccessDescriptor),
        u.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs →
        u.mem = x.mem → u.events = x.events → CycleExecReady u →
        let m := (activeWalk a (lengthAt x.regs).toNat x.regs seed).run
        StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (encode a)
    StoreOutcome m x ∧ StoreTerminal m x := by
  have sel : select (encode a) (some (-1)) = some (.extra .st1bBi) :=
    selectIff.mpr ⟨encode_mask a, by decide⟩
  exact (storeBiQuery (real := real) a rfl sel x ready phase enc matched walk).2.2

theorem storeBiTransfer {real : Type} [SailReal real] (a : Fields)
    (x : State) (ready : Ready .st1bBi x) (phase : CycleExecReady x) (enc : ThisInstrA64 x.regs)
    (matched : MatchesChipFull gb10 x.regs)
    (walk : (a.rn.toNat ≠ 31 ∨ LdstKit.spBad x.regs = false) →
      ¬ idleMask a (lengthAt x.regs).toNat x.regs →
      ∀ (t u : State) (seed : AccessDescriptor),
        t.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs →
        CycleExecReady t → u.regs = t.regs → u.mem = t.mem → u.events = t.events →
        CycleExecReady u →
        let m := (activeWalk a (lengthAt x.regs).toNat t.regs seed).run
        StoreOutcome m u ∧ StoreTerminal m u) :
    let m : SailM Unit := __DecodeExecute (real := real) .__A64 (encode a)
    StoreOutcome m x ∧ StoreTerminal m x := by
  have sel : select (encode a) (some (-1)) = some (.extra .st1bBi) :=
    selectIff.mpr ⟨encode_mask a, by decide⟩
  exact (storeBiWalk (real := real) a rfl sel x ready phase enc matched walk).2.2

end

end CertiFFI.Card.Rules.Std.SveV1
