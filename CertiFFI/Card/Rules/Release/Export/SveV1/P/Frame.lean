/- SPDX-License-Identifier: Apache-2.0 -/
module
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

def SameFlags (s z : State) : Prop :=
  z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
  z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V

theorem cntbFrame {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .cntb))
    (ready : Ready .cntb s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    SameFlags s z ∧
    z.regs._P = s.regs._P ∧ z.regs._Z = s.regs._Z ∧
    ∀ i : Fin 31, i.val ≠ (w.extractLsb' 0 5).toNat →
      z.regs.gpr[i.val] = s.regs.gpr[i.val] := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Cntb.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok ⊢
  obtain ⟨u, same, finish⟩ := cntbSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨a, run, regs⟩ := Finish.cntb_finish_returns x.imm4 x.pattern x.rd u
  have za : z = a := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  unfold SameFlags
  rw [za, regs, same.1, Cntb.field_rd]
  unfold IsaWitness.Std.Forms.AddSubShift.writeX64
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
    intro i hi
    simp only [Vector.getElem_setIfInBounds, Ne.symm hi, ite_false] <;> rfl

theorem dupFrame {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .dup))
    (ready : Ready .dup s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    SameFlags s z ∧
    ∀ i : Fin 32, i.val ≠ (w.extractLsb' 0 5).toNat →
      z.regs._Z[i.val] = s.regs._Z[i.val] := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Dup.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok ⊢
  obtain ⟨u, same, finish⟩ := dupSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨a, _, run, regs⟩ := Finish.dup_finish_returns (Dup.destination x)
    (lengthAt s.regs).toNat (Dup.width x) x.rn u
  have za : z = a := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  unfold SameFlags
  rw [za, regs, same.1, Dup.field_zd]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro i other
  unfold SimdReg.updateZ
  apply Vector.getElem_set_ne <;>
    first | exact other | exact Ne.symm other | exact i.isLt | exact (Dup.destination x).isLt

theorem ptrueFrame {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .ptrue))
    (ready : Ready .ptrue s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    SameFlags s z ∧
    ∀ i : Fin 16, i.val ≠ (w.extractLsb' 0 4).toNat →
      z.regs._P[i.val] = s.regs._P[i.val] := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Ptrue.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok ⊢
  obtain ⟨u, same, finish⟩ := ptrueSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨a, _, run, regs, _⟩ := Finish.ptrue_finish_returns (Ptrue.destination x)
    (lengthAt s.regs).toNat (Ptrue.width x) x.pattern u
  have za : z = a := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  unfold SameFlags
  rw [za, regs, same.1, Ptrue.field_pd]
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  intro i other
  unfold Write.updateP
  apply Vector.getElem_set_ne <;>
    first | exact other | exact Ne.symm other | exact i.isLt | exact (Ptrue.destination x).isLt

theorem whileloFrame {real : Type} [SailReal real] {w : BitVec 32} {floor : Option Int}
    {s z : State} (sel : select w floor = some (.extra .whilelo))
    (ready : Ready .whilelo s) (phase : CycleExecReady s)
    (enc : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (ok : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    z.regs.gpr = s.regs.gpr ∧ z.regs._Z = s.regs._Z ∧
    ∀ i : Fin 16, i.val ≠ (w.extractLsb' 0 4).toNat →
      z.regs._P[i.val] = s.regs._P[i.val] := by
  haveI := stepSupplier
  obtain ⟨x, eq⟩ := Whilelo.encode_onto w (selectIff.mp sel).1
  rw [← eq] at ok ⊢
  obtain ⟨u, same, finish⟩ := whileloSuccess (real := real) x s z ready phase enc matched ok
  obtain ⟨a, _, _, run, regs, _⟩ := Finish.whilelo_finish_returns (Whilelo.destination x)
    (lengthAt s.regs).toNat (Whilelo.width x) (Whilelo.rsize x) x.rn x.rm u
  have za : z = a := (EStateM.Result.ok.inj (finish.symm.trans run)).2
  rw [za, regs, same.1, Whilelo.field_pd]
  refine ⟨rfl, rfl, ?_⟩
  intro i other
  unfold Write.updateP
  apply Vector.getElem_set_ne <;>
    first | exact other | exact Ne.symm other | exact i.isLt | exact (Whilelo.destination x).isLt

end CertiFFI.Card.Rules.Std.SveV1
