/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.Said.Wrong
noncomputable section
namespace CertiFFI.Card.Tests.Said
open CertiFFI.Card.Entry.CallSafety.Said CertiFFI.Card.Entry.CallSafety.Said.Listed CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std (State)
local instance edgeInput : SynCore.Input :=
  ⟨fun i => if i = 4095 ∨ i = 32 then 65 else 0,
    (Vector.replicate 31 32).set 2 4095, 128, false, 0⟩
def edgeState := state mp 72
def atEdge := snap env owner [] edgeState

theorem firstByte : atEdge.readable 4095 ∧ Claim.memory edgeState 4095 = some 65 := by
  have ok : mp.rangeOK 4095 1 = true := by decide +kernel
  have gr := structRead mp 72 4095 1 rfl ok
  have h := (readElement mp 72 4095 1 65 rfl ok (by
    intro i
    have : i = 0 := Fin.ext (by omega)
    subst i
    rfl)).bytes 0 (by decide)
  change Claim.memory edgeState 4095 = some 65 at h
  exact ⟨⟨gr.present 0 (by decide),gr⟩,h⟩

open IsaWitness.Std.Translate IsaWitness.Std.UserView
theorem noTranslation :
    ((cfgAt SynCore.base 4096).bind fun c =>
      okResult (translate c mp.tableByte ⟨false,true,false,true⟩ 4096)) = none := by decide +kernel

theorem missing : ¬ atEdge.readable 4096 := by
  have h : (Claim.memory edgeState 4096).isSome = false := by
    unfold edgeState Claim.memory
    rw [Mapping.reset]
    unfold el0ReadByte?
    cases e : cfgAt (state mp 72) 4096 with
    | none => rfl
    | some c =>
      have miss := noTranslation
      rw [← mp.cfg (d:=edgeInput) 72, e] at miss
      have valid := (Mapping.byteOfRange rangeOK 0 (by decide)).valid
      simp only [Option.bind_eq_bind,Option.bind_some] at miss ⊢
      rw [Mapping.walk valid e,miss]
      rfl
  exact fun r => Bool.noConfusion (h.symm.trans r.1)

theorem actualHole : atEdge.readable 4095 ∧ Claim.memory edgeState 4095 = some 65 ∧
    ¬ atEdge.readable 4096 ∧ ¬ ∃ m, d.Finds 0 owner [] env edgeState m :=
  ⟨firstByte.1,firstByte.2,missing,unreadable 1 (by decide) missing⟩
end CertiFFI.Card.Tests.Said
