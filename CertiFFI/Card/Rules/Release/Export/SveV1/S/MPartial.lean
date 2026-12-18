/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Sites
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.MCycle
public import CertiFFI.Card.Rules.Release.Export.SveV1.S.Control
import IsaWitness.ModelIface.Step.Export.S3DataAbort
public import CertiFFI.Card.Execution.Release.Export.SveGateMemory
public import IsaWitness.ModelIface.Step.Export.SveV1.C
public import CertiFFI.Card.Execution.Release.Export.SveActualEvents
public import CertiFFI.Card.Execution.Release.Export.SveErrorMemory
public import CertiFFI.Card.Execution.Release.Export.SveGateClass
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Exception
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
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
set_option maxHeartbeats 2200000

open IsaWitness.Std.SimdLength
variable {real : Type} [SailReal real] {s f x z t : State} {w : BitVec 32}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

open Bytes IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Std.Leak.TypedMem
namespace St1bBi
open IsaWitness.Std.SveV1.St1bBi

@[expose] noncomputable def PartialMemory (x : Fields) (vl : Nat) (s z final : State) : Prop :=
  let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let src := zValue (zt x) vl s.regs
  let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
  Mask.anyActive m (width x) = true ∧
  ∃ (v : State) (seed : AccessDescriptor),
    let a := accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed s.regs
    v.regs = s.regs ∧ v.mem = s.mem ∧ v.events = s.events ∧
    (Bytes.store m src (width x) (lanes x vl) addr a).run v =
      .error (.User (.Error_ExceptionTaken ())) z ∧
    ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State),
      ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active m (width x) j) =
        done ++ i :: rest ∧
      Completed (fun j : Nat => Mem_set (addr j) 1 a (lowByte src (width x) j)) done v u ∧
      Mem_set (addr i) 1 a (lowByte src (width x) i) u =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      SveAbortTrace (addr i) a v.regs z ∧ St1bFaultMemory (addr i) a u final

theorem partialAtEnd {a : Fields} {vl : Nat} {u : State} {idx : Int}
    (ram : DataMemoryBacked x) (mem : Mem.Store.MemPremises x) (inv : ExecInvW [] x x)
    (hr : u.regs = Register.SEE.set idx x.regs) (hm : u.mem = x.mem) (phase : CycleExecReady u)
    (fault : St1bBiFault a vl u z) (idle : Register.SPESampleInFlight.get z.regs = false)
    (done : userEnd z = .ok () t) : PartialMemory a vl u z t := by
  obtain ⟨active, v, seed, vr, vm, ve, run, ids, i, rest, y, cut, pre, _, iy, bad, trace⟩ := fault
  obtain ⟨rv, mv, iv⟩ := sveWalkFrame ram mem inv (vr.trans hr) (vm.trans hm)
    (IsaWitness.ModelIface.Step.S3DataAbort.Facts.cycleExecReady_sameRegs vr phase)
  let desc := accSVEV2 .MemOp_STORE false true (a.rn.toNat != 31) seed u.regs
  obtain ⟨el, ns, tx⟩ := accFixed_of_execInvW' iv (acc := desc)
    (.inl (by rw [vr]; rfl)) (.inl (by rw [vr]; rfl)) (.inl (by rw [vr]; rfl))
  have plain : desc.transactional = false ∧ desc.nonfault = false ∧ desc.firstfault = false ∧
      desc.ls64 = false ∧ desc.tagaccess = false ∧ desc.a32lsmd = false :=
    ⟨tx, rfl, rfl, rfl, rfl, rfl⟩
  let addr := address a.imm4.toInt (lanes a vl) (Bytes.base a.rn u.regs)
  rcases storeByteMemory (va := addr i) (lowByte (zValue (zt a) vl u.regs) (width a) i)
      rfl rfl el ns plain rv iy mv with ⟨_, ok, _⟩ | ⟨_, err, _, _, _, effect⟩
  · cases bad.symm.trans ok
  cases bad.symm.trans err
  refine ⟨active, v, seed, vr, vm, ve, run, ids, i, rest, y, cut, pre, bad, trace, ?_⟩
  obtain ⟨m, tags⟩ := endMemory idle done
  unfold St1bFaultMemory
  rw [m, tags]
  exact effect

end St1bBi

theorem storePartialMemory (H : FetchHyp s c acc)
    (matched : MatchesChipFull gb10 s.regs)
    (site : CertiFFI.Card.Rules.Std.SveV1.Libc.OperandSite w DeltaKey.st1bBi)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (obs : cycleA64Word s = some w) (above : t.regs.PSTATE.EL ≠ EL0) :
    ∃ drawn f x z, ReachExec s f x drawn w ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) t) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () t ∧
        let entry := Register.SEE.set DeltaKey.st1bBi.desc.see x.regs
        SveGateReceipt entry z ∨
          ∃ (a : St1bBi.Fields) (u : State), St1bBi.encode a = w ∧ St1bBi.width a = 8 ∧
            a.rn.toNat ≠ 31 ∧ u.regs = entry ∧ u.mem = x.mem ∧ CycleExecReady u ∧
            (St1bBi.finish a (lengthAt x.regs).toNat).run u =
              .error (.User (.Error_ExceptionTaken ())) z ∧
            St1bBi.PartialMemory a (lengthAt x.regs).toNat u z t)) := by
  obtain ⟨drawn, f, x, z, reach, paths⟩ := storeAbortCycle H matched site ok obs above
  refine ⟨drawn, f, x, z, reach, paths.imp_right ?_⟩
  rintro ⟨dec, done, path⟩
  refine ⟨dec, done, path.imp_right ?_⟩
  obtain ⟨_, ram, mem, inv⟩ := sveFetchFrame H reach (by cases H.tr <;> assumption)
  have idle := takenIdle H matched reach (maskOfSelection (IsaWitness.Std.SveV1.Libc.selectedAt site.selected)) dec
  rintro ⟨a, u, word, width, baseReg, hr, hm, phase, run, fault⟩
  exact ⟨a, u, word, width, baseReg, hr, hm, phase, run,
    St1bBi.partialAtEnd ram mem inv hr hm phase fault idle done⟩

end CertiFFI.Card.Rules.Std.SveV1
