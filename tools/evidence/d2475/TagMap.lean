module
public import TagTest
@[expose] public noncomputable section
open OSWitness.Machine OSWitness.Contract IsaWitness.Std.Translate
open IsaWitness.Release.Export.LtbSealIrqWitness
namespace TagTest

theorem mapEq : uNext.map = u.map := by
  change userMap stQ = userMap qPre
  funext x
  unfold userMap readTranslation fetchTranslation el0FetchPA? el0Write?
  rw [paEq, cfg]
  cases hc : cfgAt stQ x with
  | none => simp only [Option.map_none, Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, tr x c hc]
