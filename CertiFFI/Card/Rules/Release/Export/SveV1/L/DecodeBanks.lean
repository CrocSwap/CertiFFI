/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.FinishBanks
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.BytePath
public import IsaWitness.Release.Export.SveV1.B

public section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.SimdLength Exception
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem loadDecodeBanks {real : Type} [SailReal real] {s : State} {w : BitVec 32}
    (hit : w &&& DeltaKey.ld1bBi.desc.mask = DeltaKey.ld1bBi.desc.value)
    (ready : Ready .ld1bBi s) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s) :
    let res := (__DecodeExecute (real := real) .__A64 w : SailM Unit) s
    (∀ z, res = .ok () z →
      z.regs.PSTATE = s.regs.PSTATE ∧ z.regs.gpr = s.regs.gpr ∧ z.regs._P = s.regs._P ∧
      ∀ j : Fin 32, j.val ≠ (w.extractLsb' 0 5).toNat → z.regs._Z[j] = s.regs._Z[j]) ∧
    ∀ ex z, res = .error (.User ex) z → IsExceptionTaken ex = true →
      z.regs.__BranchTaken = true ∧ z.regs.PSTATE.EL ≠ EL0 ∧
      z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
      z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
      z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨a, rfl⟩ := Ld1bBi.encode_onto w hit
  let entry := Register.SEE.set DeltaKey.ld1bBi.desc.see s.regs
  let saved := fun (_ : State) (z : State) =>
    z.regs.__BranchTaken = true ∧ z.regs.PSTATE.EL ≠ EL0 ∧
    z.regs.gpr = s.regs.gpr ∧ z.regs.SP_EL0 = s.regs.SP_EL0 ∧
    z.regs.bank_BitVec_64 (elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V
  have paths := byteSitePath (real := real) _ ld1bBiStep IsaWitness.Forms.Impl.Forms.Sve.Ld1bBi.body
    rfl a s ready matched inv (Ld1bBi.finish a) (fun _ => rfl)
    (fun z => ∃ val, z.regs = SimdReg.updateZ (Ld1bBi.zt a) val entry) saved (by
      intro u hr hm
      rcases loadFinishBanks a matched ram mem inv hr hm with ⟨t, v, ok, eq⟩ | fault
      · rw [hr] at eq
        exact .inl ⟨t, ok, v, eq⟩
      · exact .inr fault)
  constructor
  · intro z ok
    obtain ⟨val, eq⟩ := paths.1 z ok
    rw [eq, Ld1bBi.field_zt]
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro i other
    change (s.regs._Z.set (Ld1bBi.zt a) val)[i.val] = _
    apply Vector.getElem_set_ne <;>
      first | exact other | exact Ne.symm other | exact i.isLt | exact (Ld1bBi.zt a).isLt
  · intro ex z bad taken
    have eq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | cases taken
    subst ex
    rcases paths.2 z bad with ⟨gate, branch, level⟩ | ⟨_, _, _, _, _, fault⟩
    · obtain ⟨g, sp⟩ := trapBanks (.inl gate)
      have controls := trapControls (.inl gate)
      exact ⟨branch, level, g, sp, controls⟩
    · exact fault

end CertiFFI.Card.Rules.Std.SveV1
