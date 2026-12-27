/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferTables
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0O3CO13b

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

private theorem short_walk {r : Regs} {s : State} (w : WalkBase r s) : WalkBaseM r s := by
  obtain ⟨a, b, _, rest⟩ := w
  exact ⟨a, b, rest⟩

/-- Public equality outside the first run's exact label suffices to
match the second run's translations. The walk controls are shared and
the first run reads only public table bytes, also on a fault. -/
theorem paired_layout {s t : State} {base pa pb : BitVec 64} {r : Regs}
    (sys : CardEntryS base pa pb s)
    (ws : WalkBase r s) (wt : WalkBase r t)
    (ds : Debug.Off s) (dt : Debug.Off t)
    (low : Low (ltbLab base pa pb (operandPAs s pa pb) r 0).lab s t) :
    operandPAs t pa pb = operandPAs s pa pb ∧
    (CodePAs base (operandPAs s pa pb) s → CodePAs base (operandPAs s pa pb) t) := by
  have hw := walkRegsEqHDE_of_ltbCore (k := 0) low.regs (short_walk ws) (short_walk wt) ds dt
  have cfg := CertiFFI.Card.Rules.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed
    (s₁ := s) (s₂ := t) hw
  have tr (v : BitVec 64) (c : Cfg) (hc : cfgAt s v = some c) (acc : Access) :
      translate c (memOf t) acc v = translate c (memOf s) acc v := by
    apply IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk.readSetLocal
    intro a ha i hi
    have publicByte := operand_tables sys v c acc
      (by rwa [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none]) a ha i hi
    have eq := low.mem (a + i) publicByte
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?]
    simp only [Std.ExtHashMap.get?_eq_getElem?] at eq
    rw [eq]
  have reads (v : BitVec 64) : el0ReadPA? t v = el0ReadPA? s v := by
    cases hc : cfgAt s v with
    | none => simp [el0ReadPA?, ← cfg v, hc]
    | some c => simp [el0ReadPA?, ← cfg v, hc, tr v c hc]
  constructor
  · funext q
    simp only [operandPAs, reads]
  · intro code j hj c hc p u hr
    rw [← cfg] at hc
    rw [tr _ c hc] at hr
    exact code j hj c hc p u hr

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
