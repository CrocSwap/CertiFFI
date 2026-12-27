/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Core.Export.ModelFacts
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecWrite

open IsaWitness.Release.Export.SvebM1b (run_test)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions OSWitness.Machine
open IsaWitness.ModelIface.ModelFacts
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

open IsaWitness.Std.SimdReg

def vlQ (r : Regs) := if (activePlan r).1 then lengthAt r else 128

def putQ (i : Fin 32) (v : BitVec 128) (z : Bool) (r : Regs) :=
  updateZ i (updatedZValue r._Z[i] v 128 z) r

theorem writeThen (i : Fin 32) (v : BitVec 128) (s : State)
    (h : vlQ s.regs = 128) (p : Prog) :
    ∃ t z, ((IsaWitness.Forms.Impl.SimdReg.writeV i fun _ => v).thenProg p).run s = p.run t ∧
      t.mem = s.mem ∧ t.regs = putQ i v z s.regs := by
  obtain ⟨t,z,l,run,mem,reg,eq⟩ := writeQ i v s
  have hl : l = 128 := eq.trans h
  subst l
  refine ⟨t,z,?_,mem,?_⟩
  · rw [Kit.LoadStore.Sequence.Facts.thenProg_run]
    change ((writeV i fun _ => v).run >>= fun _ => p.run) s = _
    simp only [bind, EStateM.bind, run]
  · rw [show (if (activePlan s.regs).1 then lengthAt s.regs else 128) = 128 from h] at reg
    exact reg

theorem putLength (i : Fin 32) (v : BitVec 128) (z : Bool) (r : Regs) :
    vlQ (putQ i v z r) = vlQ r := rfl

theorem thenEq (p q : Prog) :
    IsaWitness.Forms.Impl.Prog.thenProg p q = p.thenProg q := by
  induction p <;> simp_all only [IsaWitness.Forms.Impl.Prog.thenProg, Prog.thenProg]

theorem writePair (i j : Fin 32) (v w : BitVec 128) (s : State)
    (h : vlQ s.regs = 128) (idle : Register.SPESampleInFlight.get s.regs = false) :
    ∃ t z y, (IsaWitness.Forms.Impl.LdstKit.writeVectorPair i j v w
        IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail).run s = .ok () t ∧
      t.mem = s.mem ∧ t.regs = putQ j w y (putQ i v z s.regs) := by
  unfold IsaWitness.Forms.Impl.LdstKit.writeVectorPair
  obtain ⟨u,z,hu,mu,ru⟩ := writeThen i v s h
    ((IsaWitness.Forms.Impl.SimdReg.writeV j fun _ => w).thenProg
      IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail)
  have hv : vlQ u.regs = 128 := by rw [ru, putLength, h]
  obtain ⟨t,y,ht,mt,rt⟩ := writeThen j w u hv IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail
  rw [thenEq, thenEq, hu, ht]
  rw [ru] at rt
  refine ⟨t,z,y,?_,mt.trans mu,rt⟩
  have quiet : Register.SPESampleInFlight.get t.regs = false := by rw [rt]; exact idle
  unfold IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail
  rw [run_test, quiet]
  rfl

theorem putLow (i j : Fin 32) (v : BitVec 128) (z : Bool) (r : Regs) :
    ((putQ i v z r)._Z[j]).extractLsb' 0 128 =
      if j = i then v else (r._Z[j]).extractLsb' 0 128 := by
  by_cases e : j = i
  · subst j; simp [putQ, updateZ, lowQ]
  · simp [putQ, updateZ, show i.val ≠ j.val from fun h => e (Fin.ext h.symm), e]
end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
