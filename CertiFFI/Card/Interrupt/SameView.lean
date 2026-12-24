/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Release.Export.WalkCongr
public import OSWitness.Standard.V1SealStep

/-! Two states with the same mapping, memory and user registers have the same user side. -/

@[expose] public section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Machine
set_option autoImplicit false

theorem same_view {s t : State}
    (hc : ∀ va, Translate.cfgAt s va = Translate.cfgAt t va)
    (hm : s.mem = t.mem) (hr : userRegs s = userRegs t) :
    userSide s = userSide t := by
  have mm : Translate.memOf s = Translate.memOf t := by unfold Translate.memOf; rw [hm]
  have maps : userMap s = userMap t := by
    funext va
    simp only [userMap, readTranslation, fetchTranslation, IsaWitness.Std.UserTranslation.readTranslation,
      IsaWitness.Std.UserTranslation.fetchTranslation, Translate.el0ReadPA?, Translate.el0Write?,
      Translate.el0FetchPA?, hc, mm]
  have bytes : userMem s = userMem t := by
    funext va
    simp only [userMem, Translate.el0ReadByte?, hc, mm, hm]
  unfold userSide
  rw [hr, maps, bytes]


end CertiFFI.Card.Interrupt
