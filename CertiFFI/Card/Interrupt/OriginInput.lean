/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.OriginConfig
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Export

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open IsaWitness.Chip IsaWitness.ModelIface.Model
open ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- The three outstanding architecture obligations of the trace attribution
proof. They are proof goals, independent of the program and its kernel. -/
structure OriginOpen (s : State) : Prop where
  cfgSame : ∀ u, OriginRegsEq s.regs u.regs → ∀ va, cfgAt u va = cfgAt s va
  inScope : ∀ (u : State) (m : Mem) (va : BitVec 64) (acc : AccessDescriptor) (c : Translate.Cfg),
    OriginRegsEq s.regs u.regs → TakenMem s m → cfgAt s va = some c →
    acc.el = ArmFull.Functions.EL0 → acc.ss = SecurityState.SS_NonSecure →
    TranslateKind acc.acctype →
    (acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false) →
    InScopeV2 {u with mem := m} va acc c
  secStateEL0 : ∀ u, OriginRegsEq s.regs u.regs → ∀ a t,
    SecurityStateAtEL ArmFull.Functions.EL0 u = .ok a t → a = .SS_NonSecure

theorem resetOriginRegs (s : State) : OriginRegsEq s.regs (resetSeeV42 s).regs where
  el := rfl
  nrw := rfl
  feat := rfl
  variant := rfl
  b64 _ _ := rfl
  b128 _ _ := rfl
  b32 _ _ := rfl
  b2 _ _ := rfl
  bInt i hi := by cases i <;> first | rfl | contradiction
  bBool _ _ := rfl
  bSignal _ _ := rfl

theorem MachineProfile.origins {entry s : State} {i : Fin 20}
    (h : MachineProfile entry s) (chip : CoreMatches (GB10.core i) entry.regs)
    (base : IsaWitness.Std.MemModel.Bridge.EL0.EL0 s) (rest : OriginOpen s) :
    OriginControls s := by
  refine ⟨base.1,base.2.1,base.2.2.1,base.2.2.2,?_,rest.cfgSame,
    fun _ _ _ _ x y => originUniform x y,fun _ _ cfg => originBounds cfg,
    originPage s,rest.inScope,?_,rest.secStateEL0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v
    rw [← (WalkFrame.reset s).cfg v]
    exact Option.isSome_iff_exists.mp (h.backing.cfg v)
  · rintro a ⟨v,read⟩
    exact h.noGic read
  all_goals exact h.disabled chip (by decide +kernel)

end CertiFFI.Card.Interrupt
end
