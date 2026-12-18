/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.WhileloBits
public import IsaWitness.ModelIface.Decode.Export.SveV1.P.Values
public import CertiFFI.Card.Rules.Release.Export.SveV1.P.Success
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.UserView IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.Std.SimdLength
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
open IsaWitness.ModelIface.Decode.FormsStep

theorem cntbEncoded {real : Type} [SailReal real] (x : Cntb.Fields) {s z : State}
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 (Cntb.encode x) : SailM Unit) s = .ok () z) :
    z.regs = IsaWitness.Std.Forms.AddSubShift.writeX64 x.rd
      (Cntb.countValue x.imm4 x.pattern s.regs) (Register.SEE.set DeltaKey.cntb.desc.see s.regs) ∧
    z.mem = s.mem ∧ z.tags = s.tags := by
  haveI := stepSupplier
  obtain ⟨u, same, finish⟩ := cntbSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨a, run, regs⟩ := Finish.cntb_finish_returns x.imm4 x.pattern x.rd u
  have za : z = a := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  refine ⟨?_, (Finish.cntbMemory _ _ _ u z finish).trans same.2.1,
    (WhileloBits.cntbTags _ _ _ u z finish).trans same.2.2.1⟩
  rw [za, regs, same.1]
  rfl

theorem whileloByte {real : Type} [SailReal real] (rn rm : BitVec 5) (pd : BitVec 4)
    {s z : State} (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64
      (Whilelo.encode ⟨0, rm, 1, rn, pd⟩) : SailM Unit) s = .ok () z) :
    let i := Whilelo.destination ⟨0, rm, 1, rn, pd⟩
    let n := (lengthAt s.regs).toNat / 8
    let r := IntKit.setNZCV (WhileloBits.byteFlags n rn rm s.regs)
      (Register.SEE.set DeltaKey.whilelo.desc.see s.regs)
    (∃ value, z.regs = Write.updateP i value r) ∧
    z.mem = s.mem ∧ z.tags = s.tags ∧
    ∀ j : Nat, j < n → j < 256 → z.regs._P[i].getLsbD j =
      decide ((Whilelo.operand 64 rn s.regs).toNat + j < (Whilelo.operand 64 rm s.regs).toNat) := by
  haveI := stepSupplier
  let x : Whilelo.Fields := ⟨0, rm, 1, rn, pd⟩
  obtain ⟨u, same, finish⟩ := whileloSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨changed, mem, tags, low⟩ := WhileloBits.finish_compare (Whilelo.destination x)
    (lengthAt s.regs).toNat rn rm u z finish
  rw [same.1] at changed low
  exact ⟨changed, mem.trans same.2.1, tags.trans same.2.2.1, low⟩

theorem whileloSite {real : Type} [SailReal real] (w : BitVec 32) (rn : BitVec 5) (pd : BitVec 4)
    (site : w = Whilelo.encode ⟨0, 2, 1, rn, pd⟩)
    {s z : State} (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    let i := Whilelo.destination ⟨0, 2, 1, rn, pd⟩
    let n := (lengthAt s.regs).toNat / 8
    z.regs.gpr = s.regs.gpr ∧ z.regs._Z = s.regs._Z ∧ z.mem = s.mem ∧ z.tags = s.tags ∧
    z.regs.PSTATE = (IntKit.setNZCV (WhileloBits.byteFlags n rn 2 s.regs) s.regs).PSTATE ∧
    (∃ value, z.regs._P = s.regs._P.set i value) ∧
    ∀ j : Nat, j < n → j < 256 → z.regs._P[i].getLsbD j =
      decide ((Whilelo.operand 64 rn s.regs).toNat + j < (Whilelo.operand 64 2 s.regs).toNat) := by
  rw [site] at ok
  obtain ⟨⟨val, regs⟩, mem, tags, low⟩ :=
    whileloByte (real := real) rn 2 pd ready phase enc matched ok
  refine ⟨?_, ?_, mem, tags, ?_, ⟨val, ?_⟩, low⟩ <;> rw [regs] <;> rfl

theorem cntbPC {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .cntb))
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.regs._PC = s.regs._PC ∧ z.regs.__BranchTaken = s.regs.__BranchTaken ∧
      ThisInstrA64 z.regs := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Cntb.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok
  obtain ⟨u, same, finish⟩ := cntbSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨a, run, regs⟩ := Finish.cntb_finish_returns x.imm4 x.pattern x.rd u
  have za : z = a := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  rw [za, regs, same.1]
  unfold IsaWitness.Std.Forms.AddSubShift.writeX64
  split <;> exact ⟨rfl, rfl, enc⟩

theorem whileloPC {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .whilelo))
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.regs._PC = s.regs._PC ∧ z.regs.__BranchTaken = s.regs.__BranchTaken ∧
      ThisInstrA64 z.regs := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Whilelo.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok
  obtain ⟨u, same, finish⟩ := whileloSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨a, _, _, run, regs, _⟩ := Finish.whilelo_finish_returns (Whilelo.destination x)
    (lengthAt s.regs).toNat (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm u
  have za : z = a := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  rw [za, regs, same.1]
  exact ⟨rfl, rfl, enc⟩

end CertiFFI.Card.Rules.Std.SveV1
