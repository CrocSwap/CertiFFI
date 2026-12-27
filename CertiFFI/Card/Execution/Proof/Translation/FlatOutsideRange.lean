/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import IsaWitness.Cycle.Export.UserReadMap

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
variable [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]


variable {s t : State}

theorem flatRead_outside_range {ws : List (Nat × BitVec 8)} {base len : Nat} (regs : t.regs =
    s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dis : ReadDescDisjoint s) (visible : ∀ w ∈ ws, ∃ v, Translate.el0ReadPA? s v = some w.1)
    (inr : ∀ w ∈ ws, base ≤ w.1 ∧ w.1 < base + len) {pc : BitVec 64}
    (out : ∀ i : Fin 4, ∀ pa, Translate.el0ReadPA? s (pc + BitVec.ofNat 64 i.val) = some pa → pa <
        base ∨ base + len ≤ pa)
    (f : BitVec 64 → BitVec 8)
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (pc + BitVec.ofNat 64 i.val) = some b → f (pc +
        BitVec.ofNat 64 i.val) = b) :
    ∀ i : Fin 4, ∀ b, el0ReadByte? t (pc + BitVec.ofNat 64 i.val) = some b → f (pc + BitVec.ofNat
        64 i.val) = b :=
  fun i b h => hm i b (by
    rw [← (async_read_map regs mem visible dis).2.2 _ (fun w hw he => by
      have := out i _ he
      have := inr w hw
      omega)]
    exact h)

theorem fetchWord_flat_outside_range {ws : List (Nat × BitVec 8)} {base len : Nat} (regs : t.regs =
    s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dis : ReadDescDisjoint s) (visible : ∀ w ∈ ws, ∃ v, Translate.el0ReadPA? s v = some w.1)
    (inr : ∀ w ∈ ws, base ≤ w.1 ∧ w.1 < base + len) {pc : BitVec 64}
    (out : ∀ i : Fin 4, ∀ pa, Translate.el0ReadPA? s (pc + BitVec.ofNat 64 i.val) = some pa → pa <
        base ∨ base + len ≤ pa)
    (f : BitVec 64 → BitVec 8)
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (pc + BitVec.ofNat 64 i.val) = some b → f (pc +
        BitVec.ofNat 64 i.val) = b)
    (hr : ∀ i : Fin 4, ReadableLeaf t (pc + BitVec.ofNat 64 i.val)) {w : BitVec 32}
    (hw : fetchWord? t pc = some w) : flatWordAt f pc = w :=
  flatWordAt_eq_fetch f hr (flatRead_outside_range regs mem dis visible inr out f hm) hw

end CertiFFI.Card.Execution.Proof.Translation
