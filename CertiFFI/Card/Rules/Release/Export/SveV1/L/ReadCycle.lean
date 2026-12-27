/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Frame
public import IsaWitness.Release.Export.SveV1.L.ReadTrace
public import IsaWitness.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import IsaWitness.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import IsaWitness.Release.Export.SveRegisterCuts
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

open IsaWitness.Std.SveV1 (ReadTraceBI loadReadTrace loadUserBI spFaultExit)
@[expose] public noncomputable section
open IsaWitness.Std.SveV1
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
open Exception.SvcDecode Bytes IsaWitness.Std.Mem
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

theorem loadReadCycleBI {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    ∃ drawn f x z post, ∃ (a : Ld1bBi.Fields), ReachExec s f x drawn w ∧ Ld1bBi.encode a = w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z ∧
      retireEvent z = .ok () post ∧ userEnd post = .ok () t ∧
      (∃ val, t.regs._Z = (SimdReg.updateZ (Ld1bBi.zt a) val x.regs)._Z) ∧
      t.mem = z.mem ∧
      let vl := (lengthAt x.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let m := pValue (Ld1bBi.pg a) n x.regs
      ∃ (v : State) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
        GateFrame {x with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs} v ∧
        let addr := Ld1bBi.address a.imm4.toInt n (base a.rn x.regs)
        let desc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed v.regs
        (load m (Ld1bBi.zt a) n addr desc data init).run v = .ok () z ∧
        ReadTraceBI m (Ld1bBi.zt a) addr desc init v z t := by
  obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
  obtain ⟨_, _, _, _, _, _, _, _, _, drawn, f, x, z, post, u, val, reach, ran, pmu, done,
    bank, memory, frame, pass, update⟩ := loadUserBI H matched aligned view hit ok user
  refine ⟨drawn, f, x, z, post, a, reach, rfl, ran, pmu, done, ⟨val, ?_⟩, memory, ?_⟩
  · rw [bank, update, frame.1, Ld1bBi.field_zt]
    rfl
  let vl := (lengthAt x.regs).toNat
  have length : vl = 128 := by
    have eq := (reachedMatch H matched reach).1
    unfold vl
    rw [matchedLength eq]
    rfl
  have same : lengthAt u.regs = lengthAt x.regs := by rw [frame.1]; rfl
  simp only [loadFinish, ite_true, Ld1bBi.field_imm4, Ld1bBi.field_pg, Ld1bBi.field_rn,
    Ld1bBi.field_zt, same] at pass
  obtain ⟨v, seed, init, data, eq, path⟩ := Ld1bBi.finishCut a vl u
  have fr : GateFrame u v := by rw [eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have gate := frame.trans fr
  rcases path with transfer | ⟨_, _, fault⟩
  · refine ⟨v, seed, init, data, gate, ?_⟩
    have read := transfer.symm.trans pass
    rw [← fr.1] at read
    unfold Ld1bBi.transfer at read
    have baseEq : base a.rn v.regs = base a.rn x.regs := by rw [gate.1]; rfl
    have maskEq (n : Nat) : pValue (Ld1bBi.pg a) n v.regs = pValue (Ld1bBi.pg a) n x.regs := by
      rw [gate.1]; rfl
    rw [baseEq, maskEq] at read
    exact ⟨read, loadReadTrace _ _ _ _ data init length (storeCheckedDiv _ 8) read bank⟩
  · obtain ⟨phase, _, _, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
    have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready
      DeltaKey.ld1bBi.desc.see phase
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs gate.1 seen
    obtain ⟨_, bad, _⟩ := spFaultExit live (by rw [gate.1]; exact inv.1.1.2.1)
    cases (fault.trans bad).symm.trans pass

end CertiFFI.Card.Rules.Std.SveV1
