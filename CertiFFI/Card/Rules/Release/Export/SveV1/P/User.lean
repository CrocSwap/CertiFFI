/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.UserDefs
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Retire
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Frame
public import IsaWitness.Release.Export.SveV1.V.Retire
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
import IsaWitness.Release.Export.UserSveMatched
open IsaWitness.Std.SveV1 (reachUpdate reachedRegister)
public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier

variable {real : Type} [SailReal real] {s t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}

open IsaWitness.Std.Translate IsaWitness.Std.SimdLength

theorem registerUser (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (key : RegisterKey k) (hit : w &&& k.desc.mask = k.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧ FetchedMemory c s t ∧
    ∃ x u : State, Ready k x ∧ CycleExecReady x ∧ ThisInstrA64 x.regs ∧
      MatchesChipFull gb10 x.regs ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () u ∧
      x.regs.PSTATE = s.regs.PSTATE ∧ x.regs.gpr = s.regs.gpr ∧
      x.regs._Z = s.regs._Z ∧ x.regs._P = s.regs._P ∧
      lengthAt x.regs = lengthAt s.regs ∧ t.regs.gpr = u.regs.gpr ∧
      t.regs._P = u.regs._P ∧ t.regs._Z = u.regs._Z ∧
      t.regs.PSTATE.N = u.regs.PSTATE.N ∧ t.regs.PSTATE.Z = u.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = u.regs.PSTATE.C ∧ t.regs.PSTATE.V = u.regs.PSTATE.V := by
  obtain ⟨seen, pc, drawn, f, x, u, v, reach, dec, live, pmu, done⟩ :=
    registerRetired H matched aligned view key hit ok user
  obtain ⟨rdy, phase, enc, mt⟩ := reachedRegister H reach matched
  obtain ⟨ps, _, gp, _, zb, pb, _, len, _⟩ := prefixView IsaWitness.Export.S4.s4_fetchInstr H reach
  obtain ⟨g, p, z, _, _, _, _, flags⟩ := retireBanks live pmu done
  obtain ⟨pa, upd, tr, mem⟩ := reachUpdate H reach
  have last := (registerPost (real := real) H matched key hit reach
    (t := t) (.inl ⟨u, v, dec, pmu, done⟩)).1
  exact ⟨seen, pc, ⟨pa, upd, tr, last.trans mem⟩, x, u, rdy k, phase, enc, mt, dec,
    ps, gp, zb, pb, len, g, p, z, flags⟩

end CertiFFI.Card.Rules.Std.SveV1
