/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.LoadFinish
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FoldControl
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
namespace CertiFFI.Card.Rules.Std.SveV1
open Bytes SimdLength LdstKit
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

open Leak

theorem loadFinishPrefix {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let res := (loadFinish w imm (lengthAt s.regs).toNat).run s
    let zt : Fin 32 := ⟨(w.extractLsb' 0 5).toNat, (w.extractLsb' 0 5).isLt⟩
    (∃ t m v, res = .ok () t ∧ EventsPrefix s t ∧ ExecInvW W sX m ∧ m.regs = s.regs ∧
      t.regs = SimdReg.updateZ zt v s.regs ∧ t.mem = m.mem ∧ t.tags = m.tags) ∨
    (∃ t va, ∃ a : AccessDescriptor, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      EventsPrefix s t ∧ a.acctype = AccessType.AccessType_SVE ∧ SveAbortTrace va a s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) ∨
    ∃ u, u = { s with choiceOcc := u.choiceOcc } ∧ (w.extractLsb' 5 5).toNat = 31 ∧
      res = AArch64_SPAlignmentFault () u := by
  let vl := (lengthAt s.regs).toNat
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  cases imm
  · let x : Ld1bBr.Fields := ⟨w.extractLsb' 16 5, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩
    obtain ⟨u, seed, init, data, fr, cut⟩ := Ld1bBr.finishCut x vl s
    rcases cut with pass | ⟨rn, _, fault⟩
    · dsimp only [loadFinish, Bool.false_eq_true, ite_false, ite_true]
      erw [pass]
      exact Or.imp_right Or.inl (loadFoldPrefix (pValue (Ld1bBr.pg x) p s.regs)
        (Ld1bBr.zt x) p (Ld1bBr.address (base x.rn s.regs, Ld1bBr.offset x.rm s.regs))
        data init true seed fr ram inv memory)
    · exact .inr (.inr ⟨u, fr, rn, fault⟩)
  · let x : Ld1bBi.Fields := ⟨w.extractLsb' 16 4, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩
    obtain ⟨u, seed, init, data, fr, cut⟩ := Ld1bBi.finishCut x vl s
    rcases cut with pass | ⟨rn, _, fault⟩
    · dsimp only [loadFinish, Bool.false_eq_true, ite_false, ite_true]
      erw [pass]
      exact Or.imp_right Or.inl (loadFoldPrefix (pValue (Ld1bBi.pg x) p s.regs)
        (Ld1bBi.zt x) p (Ld1bBi.address x.imm4.toInt p (base x.rn s.regs))
        data init (x.rn.toNat != 31) seed fr ram inv memory)
    · exact .inr (.inr ⟨u, fr, rn, fault⟩)

theorem loadFinishControl {W : Footprint} {sX s : State} (w : BitVec 32) (imm : Bool)
    (ram : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (memory : Mem.Store.MemPremises sX) :
    let res := (loadFinish w imm (lengthAt s.regs).toNat).run s
    let zt : Fin 32 := ⟨(w.extractLsb' 0 5).toNat, (w.extractLsb' 0 5).isLt⟩
    (∃ t m v, res = .ok () t ∧ ExecInvW W sX m ∧ m.regs = s.regs ∧
      t.regs = SimdReg.updateZ zt v s.regs ∧ t.mem = m.mem ∧ t.tags = m.tags) ∨
    (∃ t va, ∃ a : AccessDescriptor, res = .error (.User (.Error_ExceptionTaken ())) t ∧
      a.acctype = AccessType.AccessType_SVE ∧ SveAbortTrace va a s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) ∨
    ∃ u, u = { s with choiceOcc := u.choiceOcc } ∧ (w.extractLsb' 5 5).toNat = 31 ∧
      res = AArch64_SPAlignmentFault () u := by
  rcases loadFinishPrefix w imm ram inv memory with
    ⟨t, m, v, run, _, rest⟩ | ⟨t, va, a, run, _, rest⟩ | sp
  · exact .inl ⟨t, m, v, run, rest⟩
  · exact .inr (.inl ⟨t, va, a, run, rest⟩)
  · exact .inr (.inr sp)

end CertiFFI.Card.Rules.Std.SveV1
