/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.ReadTrace
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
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
open IsaWitness.Std.Translate Exception.SvcDecode Bytes IsaWitness.Std.Mem
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

theorem loadDestinationBI (r : Regs) (d : Fin 32) (v : BitVec 2048) :
    (SimdReg.updateZ d v r)._Z[d] = v := by
  change (r._Z.set d v)[d.val] = _
  rw [Vector.getElem_set_self]

theorem loadWriteUpdateBI {vl : Nat} (d : Fin 32) (v : BitVec vl)
    (wr : (writeZ d v).run x = .ok () z) :
    ∃ upper, z.regs = SimdReg.updateZ d
      (SimdReg.updatedZValue x.regs._Z[d] v vl upper) x.regs := by
  obtain ⟨_, b, ran, _, _, update⟩ := loadWrite d v x
  cases ran.symm.trans wr
  exact ⟨b, update⟩

def LoadPatternBI (x z : State) (a : Ld1bBi.Fields) : Prop :=
  (∃ value, z.regs._Z = (SimdReg.updateZ (Ld1bBi.zt a) value x.regs)._Z) ∧
      let vl := (lengthAt x.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let m := pValue (Ld1bBi.pg a) n x.regs
      ∃ (v : State) (seed : AccessDescriptor) (init : BitVec vl) (data : BitVec 8),
        GateFrame {x with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs} v ∧
        let addr := Ld1bBi.address a.imm4.toInt n (base a.rn x.regs)
        let desc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed v.regs
        (load m (Ld1bBi.zt a) n addr desc data init).run v = .ok () z ∧
        ReadTraceBI m (Ld1bBi.zt a) addr desc init v z z

theorem loadPatternBI
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ready : Ready .ld1bBi x) (matched : MatchesChipFull gb10 x.regs)
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z)
    (a : Ld1bBi.Fields) (eq : Ld1bBi.encode a = w) : LoadPatternBI x z a := by
  subst w
  obtain ⟨_, _, _, _, _, _, _, _, u, val, frame, pass, update⟩ :=
    loadFrameBI hit ready matched ram mem inv ok
  refine ⟨⟨val, ?_⟩, ?_⟩
  · rw [update, frame.1, Ld1bBi.field_zt]
    rfl
  let vl := (lengthAt x.regs).toNat
  have length : vl = 128 := by
    unfold vl
    rw [matchedLength matched]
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
    exact ⟨read, loadReadTrace _ _ _ _ data init length (storeCheckedDiv _ 8) read rfl⟩
  · have seen := IsaWitness.ModelIface.Step.S3Undef.Facts.see_ready
      DeltaKey.ld1bBi.desc.see inv.1.1.1
    have live := IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs gate.1 seen
    obtain ⟨_, bad, _⟩ := spFaultExit live (by rw [gate.1]; exact inv.1.1.2.1)
    cases (fault.trans bad).symm.trans pass


theorem loadPatternCycleBI {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0) :
    cycleA64Word s = some w ∧ t.regs._PC = s.regs._PC + 4#64 ∧
    t.regs.gpr = s.regs.gpr ∧ t.regs._P = s.regs._P ∧
    ∃ drawn f x z post, ∃ a : Ld1bBi.Fields, ReachExec s f x drawn w ∧ Ld1bBi.encode a = w ∧
      (∃ pa update, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, update) ∧
        x.mem = applyUpdate c.ee s.mem update) ∧
      x.regs.gpr = s.regs.gpr ∧ x.regs._P = s.regs._P ∧ x.regs._Z = s.regs._Z ∧
      lengthAt x.regs = lengthAt s.regs ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z ∧
      retireEvent z = .ok () post ∧ userEnd post = .ok () t ∧
      t.regs._Z = z.regs._Z ∧ t.mem = z.mem ∧ t.tags = z.tags ∧ LoadPatternBI x z a := by
  obtain ⟨word, pc, g, p, _, _, _, _, _, drawn, f, x, z, post, _, _, reach, ran, pmu, done,
    bank, memory, _⟩ := loadUserBI H matched aligned view hit ok user
  obtain ⟨a, eq⟩ := Ld1bBi.encode_onto w hit
  obtain ⟨_, _, gpr, _, vz, pred, _, len, _⟩ := fetchView H reach
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  have ready := (reachedReady H reach).1 .ld1bBi
  have chip := (reachedMatch H matched reach).1
  have phase := (loadFrameBI hit ready chip ram mem inv ran).1
  obtain ⟨_, _, _, _, tags, _⟩ := retireBanks phase pmu done
  exact ⟨word, pc, g, p, drawn, f, x, z, post, a, reach, eq, reachUpdate H reach,
    gpr, pred, vz, len, ran, pmu, done, bank, memory, tags,
    loadPatternBI hit ready chip ram mem inv ran a eq⟩

end CertiFFI.Card.Rules.Std.SveV1
