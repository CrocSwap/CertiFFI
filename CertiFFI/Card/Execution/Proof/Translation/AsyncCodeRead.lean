/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncReadOutside

open IsaWitness.Release.Export.Proof (flatWordAt_eq_fetch)
@[expose] public noncomputable section

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Translation
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]

theorem flatRead_of_kept {s t : State} {pc : BitVec 64} (f : BitVec 64 → BitVec 8)
    (cfg : ∀ i : Fin 4, cfgAt t (pc + BitVec.ofNat 64 i.val) =
      cfgAt s (pc + BitVec.ofNat 64 i.val))
    (walk : ∀ i : Fin 4, ∀ c, cfgAt s (pc + BitVec.ofNat 64 i.val) = some c →
      ∀ a ∈ (translate c (memOf s) readAccess (pc + BitVec.ofNat 64 i.val)).reads,
        ∀ j < 8, t.mem.get? (a + j) = s.mem.get? (a + j))
    (data : ∀ i : Fin 4, ∀ pa, IsaWitness.Cycle.Proof.User.Translation.el0ReadPA? s (pc + BitVec.ofNat 64 i.val) = some pa →
      t.mem.get? pa = s.mem.get? pa)
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (pc + BitVec.ofNat 64 i.val) = some b →
      f (pc + BitVec.ofNat 64 i.val) = b)
    (hr : ∀ i : Fin 4, ReadableLeaf t (pc + BitVec.ofNat 64 i.val)) :
    (∀ i : Fin 4, ∀ b, el0ReadByte? t (pc + BitVec.ofNat 64 i.val) = some b →
      f (pc + BitVec.ofNat 64 i.val) = b) ∧
    ∀ w, fetchWord? t pc = some w → flatWordAt f pc = w := by
  have kept (i : Fin 4) := async_read_local _ (cfg i) (walk i) (data i)
  have eq := fun i b h => hm i b ((kept i).symm.trans h)
  exact ⟨eq, fun _ => flatWordAt_eq_fetch f hr eq⟩

end CertiFFI.Card.Execution.Proof.Translation
