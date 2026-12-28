/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLdpScope
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.BookScope
public import IsaWitness.Release.Export.TwoRunLdpDischarged
public import IsaWitness.Release.Export.ReadReadyViewFacts
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.LdpScope
public import IsaWitness.Release.Export.TwoRunPairHalves
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import IsaWitness.ModelIface.Step.Export.HalfA6
public import IsaWitness.ModelIface.Arch.Export.S3Straddle
/-!
# CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope

`ldpScope_of_ready` (D2122, CT0 thin interface X4): at a state with fetch readiness on `pubMem`, the
S3 hypothesis bundle and a non-T16 encoding, every 8-aligned `va` with `va + 16 ≤ 2^55` has the LDP
scope `LdpScope pubMem va`. Generic in `pubMem`, the state and `va`.

`LdpScope` claims backing for the `.ok` translation alternatives only: `DataMemoryBacked` (from the
bundle) backs a data translation's whole 4 KiB page, and the page offset is kept, so a quantity
inside one page is backed byte by byte. At an unmapped `va` the backing clause is vacuous.
-/

open IsaWitness.Release.Export.TwoRunLdpScope (quantity_scope)
open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope inScope_of_view)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.ReadReadyView (MachineScope AccScope inScope_of_view)
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]

/-! ## `MachineScope` from the fetch's scope -/

/-! ## The two branches of `PairAlignedInScopeAtP va 16 true` at one state -/

/-- **One quantity** (`inQuantity16 va 16`): the whole 16 bytes in one translation. -/
private theorem pair_inQ {s : State} {va : BitVec 64} (hb : DataMemoryBacked s)
    (hms : ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
      MachineScope s (Mem.accGPR0 .MemOp_LOAD false false true D r))
    (hn : va.toNat + 16 ≤ 2 ^ 55) (hq : inQuantity16 va 16)
    (D : AccessDescriptor) (r : Regs) (hr : AccRegsOk r) :
    let acc := Mem.accGPR0 .MemOp_LOAD false false true D r
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < 16, isMMIO (pa + i) = false) ∧ pa + 16 ≤ 2 ^ 56 ∧
          (∀ i < 16, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) := by
  have h16 :=
    IsaWitness.ModelIface.Arch.S3Straddle.Facts.inQuantity16_toNat (hMF := inferInstance) hq
      (by omega) (by omega)
  exact quantity_scope hb hms (by omega) hn (by omega) D r hr

/-- **One 8-aligned half** (`[va, va + 8)`, inside one page): in scope and backed. -/
private theorem pair_half {s : State} {va : BitVec 64} (hb : DataMemoryBacked s)
    (hms : ∀ (D : AccessDescriptor) (r : Regs), AccRegsOk r →
      MachineScope s (Mem.accGPR0 .MemOp_LOAD false false true D r))
    (hal : va.toNat % 8 = 0) (hn : va.toNat + 8 ≤ 2 ^ 55)
    (D : AccessDescriptor) (r : Regs) (hr : AccRegsOk r) :
    let acc := Mem.accGPR0 .MemOp_LOAD false false true D r
    ∃ c, InScope s va acc c ∧
      ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          (∀ i < 16 / 2, isMMIO (pa + i) = false) ∧ pa + 16 / 2 ≤ 2 ^ 56 ∧
          (∀ i < 16 / 2, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome) :=
  quantity_scope hb hms (by omega) hn (by omega) D r hr

/-! ## `LoadReady ∧ AccRegsOk` (the non-pair part of `LdpScope`) -/

end CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
