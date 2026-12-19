/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SveLoadEvents
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCycleLog
public import CertiFFI.Card.Execution.Release.Export.SveUndefRoute

public section
open CertiFFI.Card.Execution.Std.SveV1
open CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Execution.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView Leak
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000

theorem decoderLog {real : Type} [SailReal real] {s x : State} {w : BitVec 32}
    (start : DecoderStart s x w)
    (post : RegisterExit ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)) :
    EventsPrefix x (resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)) := by
  obtain ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, ⟨f, drawn, reach⟩⟩ := start
  obtain ⟨ready, phase, enc, chip⟩ := reachedRegister H reach matched
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨_, ram, memory, inv⟩ := sveFetchFrame H reach mem
  by_cases reg : RegisterKey k
  · exact .of_eq (registerStateEvents reg hit (ready k) phase enc chip real)
  cases k <;> try exact (reg trivial).elim
  case ld1bBi => exact loadDecoderLog (imm := true) chip ram memory inv (ready _) hit post
  case ld1bBr => exact loadDecoderLog (imm := false) chip ram memory inv (ready _) hit post
  case st1bBi => exact storeDecoderLog (imm := true) chip ram memory inv (ready _) hit post
  case st1bBr => exact storeDecoderLog (imm := false) chip ram memory inv (ready _) hit post

theorem decodeEndOfRelease
    (release : ∀ (real : Type) [SailReal real] {s x w}, DecoderStart s x w →
      ∃ idx, RegisterRelease x idx (__DecodeExecute (real := real) .__A64 w)) :
    DecodeEndFacts where
  retired real _ _ _ _ _ start run := by
    obtain ⟨_, post⟩ := release real start
    cases post.outcome with
    | normal _ eq phase => rw [run] at eq; cases eq; exact phase
    | undef _ eq _ | taken _ eq _ => rw [run] at eq; cases eq
  taken real _ _ _ _ _ _ start run taken := by
    obtain ⟨_, post⟩ := release real start
    cases post.outcome with
    | normal _ eq _ => rw [run] at eq; cases eq
    | undef _ eq _ => rw [run] at eq; cases eq; cases taken
    | taken _ eq phase => rw [run] at eq; cases eq; exact phase
  undefinedEntry real _ _ _ _ _ start run := by
    obtain ⟨_, post⟩ := release real start
    obtain ⟨c, acc, H⟩ := start.fetch
    obtain ⟨f, drawn, reach⟩ := start.reach
    constructor
    · cases post.outcome with
      | normal _ eq _ | taken _ eq _ => rw [run] at eq; cases eq
      | undef _ eq phase => rw [run] at eq; cases eq; exact phase
    · cases post.terminal with
      | normal _ eq _ | taken _ eq _ _ => rw [run] at eq; cases eq
      | undef _ eq same =>
        rw [run] at eq
        cases eq
        rw [same]
        exact (reachedPhase H reach).2
  eventPrefix real _ _ _ _ start := by
    obtain ⟨_, post⟩ := release real start
    exact decoderLog start post.outcome

end CertiFFI.Card.Execution.Std.SveV1
