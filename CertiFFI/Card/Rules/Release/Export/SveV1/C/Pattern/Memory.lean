/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.C.Pattern.Memory
public import IsaWitness.Release.Export.SveV1.C.Pattern.Fault
public import IsaWitness.Release.Export.SveV1.V.Frame
import IsaWitness.Release.Export.SveV1.Step

open IsaWitness.Std.SveV1 (preempted reachUpdate reachedRegisterEvents selectedFrame)
open IsaWitness.Std.SveV1.Pattern (exceptionFrame)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1.Pattern
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Std.SveV1.Pattern
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception.SvcDecode
open IsaWitness.Std.Translate Exception
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 18000
variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor}

theorem preempt (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (absent : cycleA64Word s = none) :
    t.mem = s.mem ∧ t.regs.PSTATE.EL ≠ EL0 ∧ t.regs.gpr = s.regs.gpr ∧
    t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC ∧
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨upper, _, _, _, _, _, _, _, _, level, receipt, _⟩ :=
    preempted H matched aligned view ok absent
  obtain ⟨g, _⟩ := interruptBanks receipt
  have saved := entryFlags receipt
  obtain ⟨_, _, _, _, _, _, _, _, _, mem, _⟩ := receipt
  refine ⟨mem, upper, g, ?_⟩
  rw [level]
  exact saved

theorem footprint (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) :
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      (t.mem ≠ applyUpdate c.ee s.mem u →
        k = .ld1bBr ∨ k = .ld1bBi ∨ k = .st1bBr ∨ k = .st1bBi) := by
  have frame : ∃ drawn f x, ReachExec s f x drawn w ∧ (RegisterKey k → t.mem = x.mem) := by
    by_cases user : t.regs.PSTATE.EL = EL0
    · obtain ⟨_, _, drawn, f, x, reach, _, z, _, dec, _, _, _, _, _, _, mem, _⟩ :=
        selectedFrame H matched aligned view hit ok user
      refine ⟨drawn, f, x, reach, fun reg => ?_⟩
      have eq := (reachedRegisterEvents (real := real) H matched reach k reg hit).2.1
      rw [dec] at eq
      exact mem.trans eq
    · obtain ⟨_, _, _, drawn, f, x, z, _, reach, dec, mem⟩ :=
        exceptionFrame H matched hit ok obs user
      refine ⟨drawn, f, x, reach, fun reg => ?_⟩
      have eq := (reachedRegisterEvents (real := real) H matched reach k reg hit).2.1
      rw [dec] at eq
      exact mem.trans eq
  obtain ⟨_, _, _, reach, retained⟩ := frame
  obtain ⟨pa, u, tr, mem⟩ := reachUpdate H reach
  refine ⟨pa, u, tr, fun changed => ?_⟩
  have byte : ¬ RegisterKey k := fun reg => changed ((retained reg).trans mem)
  cases k <;> first | exact (byte trivial).elim | simp

end CertiFFI.Card.Rules.Std.SveV1.Pattern
