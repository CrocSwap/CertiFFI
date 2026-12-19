/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.Cases

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000


open MsrImmediate

private theorem ask_el2 {k : Bool → Prog} (h : ∀ b, Safe (k b)) :
    Safe (IsaWitness.Forms.Impl.SimdAccess.askEL2 k) :=
  fun _ => ⟨⟨⟨h true _, ⟨⟨h true _, h false _⟩, h false _⟩⟩, h true _⟩, h false _⟩

private theorem ask_host {k : Bool → Prog} (h : ∀ b, Safe (k b)) :
    Safe (IsaWitness.Forms.Impl.SimdAccess.askHost k) := by
  let next := fun enabled : Bool =>
    if enabled then
      IsaWitness.Forms.Impl.SimdAccess.testRegs IsaWitness.Forms.Impl.SimdAccess.hostBits
        (k true) (k false) else k false
  have ok : Safe (IsaWitness.Forms.Impl.SimdAccess.askEL2 next) := by
    apply ask_el2
    intro b
    cases b
    · exact h false
    · exact fun _ => ⟨h true _, h false _⟩
  exact fun _ => ⟨⟨ok _, ok _⟩, h false _⟩

private theorem write (f : PSTATEField) (v : BitVec 4) : Safe (writePState f v) :=
  safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩) (fun _ _ => trivial)

private theorem daif_ok (f : PSTATEField) (v : BitVec 4) : Safe (daif f v) := by
  have trap (el : BitVec 2) : Safe (trapThen el (writePState f v)) :=
    safe_call (fun _ => ⟨⟨trivial, trivial⟩, trivial⟩) (fun _ => write f v)
  have ok : Safe (daifTrap f v) := by
    unfold daifTrap
    dsimp only
    apply ask_el2
    intro b
    cases b
    · exact trap EL1
    · exact fun _ => ⟨trap EL2 _, trap EL1 _⟩
  unfold daif
  dsimp only
  apply ask_host
  intro b
  cases b
  · exact fun _ => ⟨ok _, write f v _⟩
  · exact ok

private theorem selected_ok (op : BitVec 3) (v : BitVec 4) : Safe (selected op v) := by
  have gate (feat : Feature) (f : PSTATEField) : Safe (featureGate feat f v) :=
    fun _ => ⟨write f v _, trivial⟩
  unfold selected
  split <;> repeat' first | exact gate _ _ | exact daif_ok _ _ | exact fun _ => trivial | split

theorem msri_scoped : Scoped MsrImmediate.data := by
  refine safe_cases MsrImmediate.body _ _ MsrImmediate.encode ?_
  intro b x _
  unfold MsrImmediate.body
  split
  · exact fun _ => trivial
  apply safe_eod
  refine safe_call (fun _ => ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩) ?_
  intro _
  unfold continuation
  split
  · exact selected_ok _ _
  · exact fun _ => trivial


end CertiFFI.Card.Execution.Memory.Translation.Scope357
