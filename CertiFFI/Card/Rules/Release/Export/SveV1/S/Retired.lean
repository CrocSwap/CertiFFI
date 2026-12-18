/- SPDX-License-Identifier: Apache-2.0 -/
module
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
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false
attribute [local instance] stepSupplier
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak
open IsaWitness.Std.Translate IsaWitness.Std.Exception.SvcDecode
set_option maxRecDepth 20000
set_option maxHeartbeats 160000
open IsaWitness.ModelIface.Step.Leak.L3A

open IsaWitness.Std.SimdLength Bytes

theorem storeBiRetired {real : Type} [SailReal real]
    {w : BitVec 32} {s t : State} {c : Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    t.regs.gpr = s.regs.gpr ∧ t.regs._P = s.regs._P ∧ t.regs._Z = s.regs._Z ∧
    t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V ∧
    ∀ x : St1bBi.Fields, St1bBi.encode x = w →
      ∃ drawn f a z y pa up, ReachExec s f a drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) a = .ok () z ∧
        okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, up) ∧
        y.mem = applyUpdate c.ee s.mem up ∧
        y.regs = Register.SEE.set DeltaKey.st1bBi.desc.see a.regs ∧
        t.mem = z.mem ∧ St1bBi.Writes x s.regs y z ∧
        (St1bBi.idleMask x (lengthAt s.regs).toNat s.regs → t.mem = y.mem) := by
  obtain ⟨_, _, drawn, f, a, reach, _, z, v, decode, _, _, _, gpr, pm, zm, post, _, _, _,
    _, n, zero, carry, overflow⟩ :=
    selectedFrame (k := .st1bBi) H matched aligned view hit ok user
  obtain ⟨chip, _⟩ := reachedMatch H matched reach
  have ready := (reachedReady H reach).1 .st1bBi
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase, ram, memory, inv⟩ := sveFetchFrame H reach mem
  obtain ⟨ps, _, g, sp, vec, pred, _, len, _⟩ := fetchView H reach
  have reg := (storeBiSuccess chip ram memory inv ready hit decode).1
  rw [reg] at gpr pm zm n zero carry overflow
  refine ⟨gpr.trans g, pm.trans pred, zm.trans vec, n.trans (congrArg ProcState.N ps),
    zero.trans (congrArg ProcState.Z ps), carry.trans (congrArg ProcState.C ps),
    overflow.trans (congrArg ProcState.V ps), ?_⟩
  intro x word
  obtain ⟨_, idle, y, regs, before, _, writes⟩ :=
    St1bBi.selectedWrites chip ram memory inv ready hit decode x word
  obtain ⟨pa, up, addr, update⟩ := reachUpdate H reach
  refine ⟨drawn, f, a, z, y, pa, up, reach, decode, addr, before.trans update, regs, post, ?_, ?_⟩
  · have hm (j : Nat) : pValue (St1bBi.pg x) j a.regs = pValue (St1bBi.pg x) j s.regs := by
      unfold pValue
      rw [pred]
    have hz (j : Nat) : zValue (St1bBi.zt x) j a.regs = zValue (St1bBi.zt x) j s.regs := by
      unfold zValue
      rw [vec]
    have hb : base x.rn a.regs = base x.rn s.regs := by unfold base; rw [g, sp]
    unfold St1bBi.Writes at writes ⊢
    dsimp only at writes ⊢
    rw [len, hm, hz, hb] at writes
    exact writes
  · intro off
    refine post.trans ((idle ?_).trans before.symm)
    unfold St1bBi.idleMask pValue
    rw [len, pred]
    exact off

end CertiFFI.Card.Rules.Std.SveV1
