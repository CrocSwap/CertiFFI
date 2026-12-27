/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.L.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Pattern
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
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

open IsaWitness.Std.SveV1 (LoadPatternBI ReadTraceBI loadPatternCycleBI)
@[expose] public noncomputable section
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

theorem loadInactiveBI {p : Nat} (m : BitVec p) :
    Mask.anyActive m 8 = false ↔ m = 0 := by
  constructor
  · intro off
    have count : (fdiv_int p (fdiv_int 8 8)).toNat = p := by
      rw [show fdiv_int 8 8 = 1 by decide]
      simp [fdiv_int, show ¬ (p : Int) < 0 by omega,
        Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg p)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [← loadMaskBit m hi, sve_inactive_mask m 8 off i (by omega)]
    simp
  · rintro rfl
    exact sve_anyActive_zero _ _

theorem loadEmptyTrace {p vl : Nat} {m : BitVec p} {d : Fin 32}
    {addr : Int → BitVec 64} {a : AccessDescriptor} {init : BitVec vl}
    (count : p = vl / 8) (size : vl = 128)
    (off : Mask.anyActive m 8 = false) (trace : ReadTraceBI m d addr a init s z t) :
    (t.regs._Z[d]).extractLsb' 0 vl = 0 ∧ z.mem = s.mem := by
  obtain ⟨u, result, _, reads, _, memory, _, _, _, bytes⟩ := trace
  have inactive (i : Nat) : Mask.active m 8 i = false := by
    rw [(loadInactiveBI m).mp off]
    exact sve_active_zero _ _ _
  have empty : ((List.range' 0 p).filter fun i : Nat => Mask.active m 8 i) = [] := by
    simp [inactive]
  rw [empty] at reads
  cases reads
  refine ⟨?_, memory⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨_, zero⟩ | ⟨on, _⟩ := bytes (i / 8) (by omega)
  · have bit := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) zero
    have eq : 8 * (i / 8) + i % 8 = i := by omega
    simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 8), eq, hi] using bit
  · simp only [inactive] at on
    cases on

theorem loadEmptyBI (a : Ld1bBi.Fields) (matched : MatchesChipFull gb10 x.regs)
    (path : LoadPatternBI x z a)
    (off : Mask.anyActive (pValue (Ld1bBi.pg a)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt x.regs).toNat 8)) x.regs) 8 = false) :
    (z.regs._Z[Ld1bBi.zt a]).extractLsb' 0 (lengthAt x.regs).toNat = 0 ∧ z.mem = x.mem := by
  obtain ⟨_, v, _, _, _, frame, _, trace⟩ := path
  obtain ⟨zero, memory⟩ := loadEmptyTrace (storeCheckedDiv _ 8)
    (congrArg Int.toNat (matchedLength matched)) off trace
  exact ⟨zero, memory.trans frame.2.1⟩

theorem loadEmptyCycleBI {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (user : t.regs.PSTATE.EL = EL0)
    (a : Ld1bBi.Fields) (eq : Ld1bBi.encode a = w)
    (off : Mask.anyActive (pValue (Ld1bBi.pg a)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) 8 = false) :
    (t.regs._Z[Ld1bBi.zt a]).extractLsb' 0 (lengthAt s.regs).toNat = 0 ∧
    ∃ pa u, okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.mem = applyUpdate c.ee s.mem u := by
  obtain ⟨_, _, _, _, _, _, x, z, _, b, reach, enc, ⟨pa, u, tr, fetch⟩, _, pred, _, len,
    _, _, _, bank, memory, _, path⟩ := loadPatternCycleBI H matched aligned view hit ok user
  have same := Ld1bBi.encode_inj (enc.trans eq.symm)
  subst b
  have mask (n : Nat) : pValue (Ld1bBi.pg a) n x.regs = pValue (Ld1bBi.pg a) n s.regs := by
    simp only [pValue, pred]
  obtain ⟨zero, mem⟩ := loadEmptyBI a (reachedMatch H matched reach).1 path
    (by rw [len, mask]; exact off)
  rw [len] at zero
  exact ⟨by rw [bank]; exact zero, pa, u, tr, memory.trans (mem.trans fetch)⟩

end CertiFFI.Card.Rules.Std.SveV1
