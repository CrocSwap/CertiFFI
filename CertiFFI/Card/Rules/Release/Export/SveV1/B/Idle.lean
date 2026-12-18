/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.ByteSites
public import IsaWitness.Release.Export.SveV1.Libc
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Retired
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Empty
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Writes
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Reached
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Stop
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Execution.Release.Export.SveSelectedOutcome
public import CertiFFI.Card.Execution.Release.Export.SveSuffixLog
public import IsaWitness.Chip.Interface.SveV1.BI
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.NoUserFrames

public section
open CertiFFI.Card.Rules.Std.SveV1.Libc
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
set_option maxRecDepth 20000
set_option maxHeartbeats 160000
open IsaWitness.ModelIface.Step.Leak.L3A

open IsaWitness.Std.SimdLength Bytes

theorem gb10_sve_stage_one_active {real : Type} [SailReal real]
    {k : DeltaKey} {w : BitVec 32} {s t : State} {c : Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w k)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    let pg : Fin 16 := ⟨(w.extractLsb' 10 3).toNat, by have := (w.extractLsb' 10 3).isLt; omega⟩
    ∃ pa up, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, up) ∧
      (t.mem ≠ applyUpdate c.ee s.mem up →
        (k = .ld1bBi ∨ k = .st1bBi) ∧
        pValue pg (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs ≠ 0) := by
  have hit := (selectIff.mp (IsaWitness.Std.SveV1.Libc.selectedAt site.selected)).1
  by_cases reg : RegisterKey k
  · obtain ⟨_, _, drawn, f, a, reach, _, z, _, run, _, _, _, _, _, _, post, _⟩ :=
      selectedFrame H matched aligned view hit ok user
    obtain ⟨pa, up, tr, mem⟩ := reachUpdate H reach
    have same := (reachedRegisterEvents (real := real) H matched reach k reg hit).2.1
    rw [run] at same
    exact ⟨pa, up, tr, fun ne => (ne (post.trans (same.trans mem))).elim⟩
  rcases site.cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, x, eq, baseReg⟩ | ⟨rfl, x, eq, _⟩
  · exact (reg trivial).elim
  · exact (reg trivial).elim
  · obtain ⟨_, _, drawn, f, a, reach, _⟩ := selectedFrame H matched aligned view hit ok user
    obtain ⟨pa, up, tr, _⟩ := reachUpdate H reach
    refine ⟨pa, up, tr, fun ne => ⟨.inl rfl, ?_⟩⟩
    intro empty
    have zero : pValue (Ld1bBi.pg x)
        (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0 := by
      subst w
      simp only [Ld1bBi.field_pg] at empty
      exact empty
    obtain ⟨_, q, update, same, last⟩ :=
      loadEmptyCycleBI H matched aligned view hit ok user x eq.symm
        (by rw [zero, sve_anyActive_zero])
    rw [tr] at same
    cases same
    exact ne last
  · obtain ⟨_, _, _, _, _, _, _, all⟩ := storeBiRetired H matched aligned view hit ok user
    obtain ⟨_, _, _, _, _, pa, up, _, _, tr, mem, _, _, _, idle⟩ := all x eq.symm
    refine ⟨pa, up, tr, fun ne => ⟨.inr rfl, ?_⟩⟩
    intro empty
    apply ne
    refine (idle (St1bBi.zeroIdle ?_)).trans mem
    subst w
    simp only [St1bBi.field_pg] at empty
    exact empty

theorem gb10_sve_stage_one_idle {real : Type} [SailReal real]
    {k : DeltaKey} {w : BitVec 32} {s t : State} {c : Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w k)
    (empty : pValue ⟨(w.extractLsb' 10 3).toNat, by have := (w.extractLsb' 10 3).isLt; omega⟩
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs = 0)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    ∃ pa up, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, up) ∧
      t.mem = applyUpdate c.ee s.mem up := by
  obtain ⟨pa, up, tr, active⟩ := gb10_sve_stage_one_active H matched aligned view site ok user
  exact ⟨pa, up, tr, Classical.byContradiction fun ne => (active ne).2 empty⟩

end CertiFFI.Card.Rules.Std.SveV1
