/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Body
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Retired
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Gate
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Fetch
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Leak.TypedMem IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
variable {s f x u z t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} {idx : Int}
    {p : BytePlan}

def LoadEffectsBI (s t : State) (w : BitVec 32) : Prop :=
  let p := planOf s w false true
  (t.regs.PSTATE.EL = EL0 ∧ Observed dataVATraceV3 s t p false p.lanes ∧
    ∀ i < p.vlBits / 8, i ∉ p.lanes →
      ((projRegsSve t).zfull (w.extractLsb' 0 5).toFin).extractLsb' (8 * i) 8 = 0#8) ∨
  TransferFault dataVATraceV3 s t p false ∧ t.regs.PSTATE.EL ≠ EL0 ∧ LoadFacts.entryZ s t

theorem loadEffectsBI {decode : SailM Unit}
    (start : TransferStart (loadKey true) s w) (H : FetchHyp s c acc)
    (reach : ReachExec s f x drawn w) (exit : RetireOrTaken decode drawn x t)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (gate : GateFrame {x with regs := Register.SEE.set idx x.regs} u)
    (run : decode x = (loadFinish w true (lengthAt u.regs).toNat).run u) :
    ByteStopL {x with regs := Register.SEE.set idx x.regs} (decode x) ∨
      LoadEffectsBI s t w := by
  have ready := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready idx inv.1.1.1
  have phase := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs gate.1 ready
  obtain ⟨ru, mu, iu⟩ := sveWalkFrame (see := idx) ram mem inv gate.1 gate.2.1 phase
  obtain ⟨_, _, _, wb, host⟩ := storeFetchTaken (see := idx) H reach gate.1 gate.2.1
  obtain ⟨_, _, gpr, sp, _, pred, _, len, _⟩ := fetchView H reach
  have vl : lengthAt u.regs = lengthAt s.regs := by rw [gate.1]; exact len
  have plan : planOf u w false true = planOf s w false true := by
    simp only [planOf, vl, show u.regs.gpr = s.regs.gpr by rw [gate.1]; exact gpr,
      show u.regs.SP_EL0 = s.regs.SP_EL0 by rw [gate.1]; exact sp,
      show u.regs._P = s.regs._P by rw [gate.1]; exact pred]
  obtain ⟨v, seed, eq, path⟩ := loadFinishClosed w true (by simp)
    (vl.trans (matchedLength start.matched)) ru iu mu (wb start.wb) (host start.host)
  have fr : GateFrame u v := by rw [eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have same := gate.trans fr
  have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs fr.1 phase
  have pre : Quiet dataVATraceV3 s v := by
    obtain ⟨δ, log, nil⟩ := reachQuiet H reach start.host start.aligned start.view
    exact ⟨δ, by rw [same.2.2.2]; exact log, nil⟩
  rcases path with success | ⟨_, _, fault⟩
  · right
    unfold LoadEffectsBI
    rw [← plan]
    rcases success with ⟨z, ok, body, rows, _, _, zero⟩ | ⟨i, z, err, trace, idle, fault⟩
    · have hz := run.trans ok
      have readyZ : CycleExecReady z := by
        rcases loadControlBI w ru mu iu with ⟨a, yes, liveZ⟩ | ⟨a, no⟩
        · cases yes.symm.trans ok
          exact liveZ
        · cases no.symm.trans ok
      rcases exit with ⟨a, b, dec, pmu, done⟩ | ⟨_, _, bad, _⟩
      · cases dec.symm.trans hz
        exact .inl (loadRetired readyZ pre body rows zero pmu done)
      · cases bad.symm.trans hz
    · have hz := run.trans err
      rcases exit with ⟨_, _, ok, _⟩ | ⟨ex, a, bad, tail⟩
      · cases ok.symm.trans hz
      cases bad.symm.trans hz
      rcases tail with ⟨_, done⟩ | ⟨h, _⟩
      · obtain ⟨_, _, iv⟩ := sveWalkFrame (see := idx) ram mem inv same.1 same.2.1 live
        exact .inr (loadAbortEffects H start.matched reach same.1 pre iv.1.1
          rfl trace idle fault done)
      · cases h
  · have frame : ExecFrame v.regs := by rw [fr.1]; exact iu.1.1.2.1
    obtain ⟨z, bad, _⟩ := spFaultExit live frame
    obtain ⟨a, el, rec, regs, ctx, quiet, take⟩ := spFaultRun live frame bad
    rw [← regs.1] at take
    exact .inl (.inr ⟨a, el, rec, same.trans regs, ctx, quiet,
      ((run.trans fault).trans bad).trans take.symm⟩)

end CertiFFI.Card.Rules.Std.SveV1
