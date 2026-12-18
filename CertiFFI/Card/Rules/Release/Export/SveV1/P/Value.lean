/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Values
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Success
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem cntbValue {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .cntb))
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.mem = s.mem ∧
    ∃ x : Cntb.Fields, Cntb.encode x = w ∧
      let value := Cntb.countValue x.imm4 x.pattern s.regs
      z.regs = IsaWitness.Std.Forms.AddSubShift.writeX64 x.rd value
        (Register.SEE.set DeltaKey.cntb.desc.see s.regs) ∧
      (x.rd.toNat = 31 → z.regs.gpr = s.regs.gpr) ∧
      ∀ h : x.rd.toNat < 31, z.regs.gpr[x.rd.toNat]'h = value := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Cntb.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok
  obtain ⟨u, same, finish⟩ := cntbSuccess (real := real) x s z ready phase enc matched ok
  have mem := Finish.cntbMemory x.imm4 x.pattern x.rd u z finish
  obtain ⟨a, run, regs⟩ := Finish.cntb_finish_returns x.imm4 x.pattern x.rd u
  have za := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  rw [same.1] at regs
  refine ⟨mem.trans same.2.1, x, eq, za ▸ regs, ?_, ?_⟩
  · intro zero
    rw [za, regs, IsaWitness.Std.Forms.AddSubShift.writeX64, ite_eq_left zero]
    rfl
  · intro h
    rw [za, regs]
    simp [IsaWitness.Std.Forms.AddSubShift.writeX64, Nat.ne_of_lt h]
    <;> rfl

theorem dupValue {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .dup))
    (ready : Ready .dup s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.mem = s.mem ∧
    ∃ x : Dup.Fields, Dup.encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      ∃ (init : BitVec vl) (zero : Bool), z.regs._Z[Dup.destination x] =
        SimdReg.updatedZValue s.regs._Z[Dup.destination x]
          (Fill.fill (Sail.Int.toNatChecked (Int.ediv vl (Dup.width x)))
            (fun _ => Dup.element (Dup.width x) (Dup.operand x.rn s.regs)) init) vl zero := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Dup.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok
  obtain ⟨u, same, finish⟩ := dupSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨mem, init, zero, value⟩ := Finish.dupValue (Dup.destination x)
    (lengthAt s.regs).toNat (Dup.width x) x.rn u z finish
  rw [same.1] at value
  exact ⟨mem.trans same.2.1, x, eq, init, zero, value⟩

theorem ptrueValue {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .ptrue))
    (ready : Ready .ptrue s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.mem = s.mem ∧
    ∃ (x : Ptrue.Fields) (u : State), Ptrue.encode x = w ∧
      u.regs = Register.SEE.set DeltaKey.ptrue.desc.see s.regs ∧ u.mem = s.mem ∧
      let vl := (lengthAt s.regs).toNat
      (IsaWitness.Forms.Impl.Forms.Sve.Ptrue.finish
        (Ptrue.destination x) vl (Ptrue.width x) x.pattern).run u = .ok () z ∧
      Finish.PatternWrite (Ptrue.destination x) vl (Ptrue.width x) x.pattern u z := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Ptrue.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok
  obtain ⟨u, same, finish⟩ := ptrueSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨mem, value⟩ := Finish.ptrueValue (Ptrue.destination x)
    (lengthAt s.regs).toNat (Ptrue.width x) x.pattern u z finish
  exact ⟨mem.trans same.2.1, x, u, eq, same.1, same.2.1, finish, value⟩

theorem whileloValue {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .whilelo))
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.mem = s.mem ∧
    ∃ (x : Whilelo.Fields) (u : State), Whilelo.encode x = w ∧
      u.regs = Register.SEE.set DeltaKey.whilelo.desc.see s.regs ∧ u.mem = s.mem ∧
      let vl := (lengthAt s.regs).toNat
      (IsaWitness.Forms.Impl.Forms.Sve.Whilelo.finish
        (Whilelo.destination x) vl (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm).run u = .ok () z ∧
      Finish.CompareWrite (Whilelo.destination x) vl
        (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm u z := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Whilelo.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok
  obtain ⟨u, same, finish⟩ := whileloSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨mem, value⟩ := Finish.whileloValue (Whilelo.destination x)
    (lengthAt s.regs).toNat (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm u z finish
  exact ⟨mem.trans same.2.1, x, u, eq, same.1, same.2.1, finish, value⟩

end CertiFFI.Card.Rules.Std.SveV1
