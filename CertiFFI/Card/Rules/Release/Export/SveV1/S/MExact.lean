/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.MResult
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.StoreLane

open IsaWitness.Std.SveV1 (St1bFaultMemory)
public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Std.SimdLength
open IsaWitness.Std.Translate Exception.SvcDecode Bytes
set_option autoImplicit false
set_option maxRecDepth 20000

variable {real : Type} [SailReal real] {s t : State} {w : BitVec 32}
  {c : Translate.Cfg} {acc : AccessDescriptor}

theorem storeFaultExact (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& DeltaKey.st1bBi.desc.mask = DeltaKey.st1bBi.desc.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z ex, ReachExec s f x drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .error (.User ex) z ∧
      t.mem = z.mem ∧ ∃ pa update,
        okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, update) ∧
        x.mem = applyUpdate c.ee s.mem update ∧
        (t.mem = applyUpdate c.ee s.mem update ∨ ex = .Error_ExceptionTaken () ∧
          ∃ a, St1bBi.encode a = w ∧
          let vl := (lengthAt x.regs).toNat
          let m := pValue (St1bBi.pg a) (Sail.Int.toNatChecked (Int.ediv vl 8)) x.regs
          let src := zValue (St1bBi.zt a) vl x.regs
          let addr := St1bBi.address a.imm4.toInt (St1bBi.lanes a vl) (Bytes.base a.rn x.regs)
          let width := St1bBi.width a
          Mask.anyActive m width = true ∧
          ∃ (y : State) (d : AccessDescriptor),
            y.regs = Register.SEE.set DeltaKey.st1bBi.desc.see x.regs ∧ y.mem = x.mem ∧
            (d.acctype = .AccessType_SVE ∧ d.write = true ∧ d.read = false ∧
              d.atomicop = false ∧ d.rcw = false ∧ d.exclusive = false ∧
              d.acqsc = false ∧ d.acqpc = false ∧ d.relsc = false ∧
              d.el = y.regs.PSTATE.EL ∧ d.ss = Mem.security0 y.regs ∧
              d.transactional = Mem.tmeFlag y.regs ∧ d.nonfault = false ∧
              d.firstfault = false ∧ d.ls64 = false ∧ d.tagaccess = false ∧ d.a32lsmd = false) ∧
            ∃ (ids : List Nat) (i : Nat) (rest : List Nat) (u : State),
              ((List.range' 0 (St1bBi.lanes a vl)).filter fun j : Nat =>
                Mask.active m width j) = ids ++ i :: rest ∧
              Completed (fun j => Mem_set (addr j) 1 d (lowByte src width j)) ids y u ∧
              u.regs = y.regs ∧ ExecInvW [] y u ∧
              Mem_set (addr i) 1 d (lowByte src width i) u =
                .error (.User (.Error_ExceptionTaken ())) z ∧
              SveAbortTrace (addr i) d y.regs z ∧ St1bFaultMemory (addr i) d u z) := by
  obtain ⟨drawn, f, x, z, ex, reach, dec, last, pa, update, tr, frame, paths⟩ :=
    storeFaultResult H matched hit ok obs above
  refine ⟨drawn, f, x, z, ex, reach, dec, last, pa, update, tr, frame, paths.imp_right ?_⟩
  rintro ⟨taken, a, word, active, y, seed, regs, mem, _, ids, i, rest, u, cut, fold, tail⟩
  refine ⟨taken, a, word, active, y,
    _, regs, mem,
    ?_, ids, i, rest, u, cut, completedCalls fold, tail⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CertiFFI.Card.Rules.Std.SveV1
