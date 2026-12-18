/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The address with its TBI tag (bits 63:56) cleared (D2473). -/
def untag (x : BitVec 64) : BitVec 64 := x &&& 0x00ffffffffffffff#64

/-- Equal modulo the TBI tag (D2473). -/
def TagEq (x y : BitVec 64) : Prop := untag x = untag y

/-- The tag closure of an address set (for INCLUSION-defined sets: footprints, own writes). -/
def TagClosed (F : BitVec 64 → Prop) (x : BitVec 64) : Prop := ∃ y, F y ∧ TagEq x y

/-- The tag interior of an address set (for EXCLUSION-defined sets: every tagged twin of `x`
is in `F`). -/
def TagInterior (F : BitVec 64 → Prop) (x : BitVec 64) : Prop := ∀ y, TagEq x y → F y

/-- A low address with a zero tag: `x < 2 ^ 55` (D2473 `Untagged`, a named scope limit: tagged
pointers are outside the summaries). -/
def Untagged (x : BitVec 64) : Prop := x.toNat < 2 ^ 55

/-- The exact bytes `va + j`, `j < n` (wrapping `BitVec` addresses: reviewer-3 S2). -/
def InFootX (va : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j < n, x = va + BitVec.ofNat 64 j

/-- The bytes `va + j`, `j < n`, MODULO THE TBI TAG (D2473; see `InFootX` for exact). -/
def InFoot (va : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j < n, TagEq x (va + BitVec.ofNat 64 j)

/-- **No aliasing and no descriptor self-hit** for a write of `n` bytes at `va` (reviewer-3 A1,
A2, and the write-walk point; A1 modulo the TBI tag, D2473): (A1) a low VA that reads the same PA
(`Translate.el0ReadPA?`) as a
footprint byte is itself in the footprint (no double mapping of the written bytes); (A2) no
footprint PA lies in a translation descriptor that any walk from `s` reads (the store does not
rewrite page tables); (A3) no descriptor read by any walk OF A FOOTPRINT VA (in particular the
store's own write walk, whose AF/DBM updates `ReadDescDisjoint`, stated for read walks, does not
cover) holds a low EL0-readable byte. The deployment discharges all three (single thread, private
anonymous mappings, page tables not EL0-mapped: D-LINUXMAP census). -/
def WriteNoAlias (s : State) (va : BitVec 64) (n : Nat) : Prop :=
  (∀ x : BitVec 64, x.getLsbD 55 = false → ∀ j < n, ∀ pa : Nat,
    el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa → el0ReadPA? s x = some pa → InFoot va n x) ∧
  (∀ j < n, ∀ pa : Nat, el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa →
    ∀ (y : BitVec 64) (c : Cfg) (acc : Access), cfgAt s y = some c →
      ∀ d ∈ (translate c (memOf s) acc y).reads, ¬ (d ≤ pa ∧ pa < d + 8)) ∧
  (∀ (x : BitVec 64) (pa : Nat), x.getLsbD 55 = false → el0ReadPA? s x = some pa →
    ∀ j < n, ∀ (c : Cfg) (acc : Access), cfgAt s (va + BitVec.ofNat 64 j) = some c →
      ∀ d ∈ (translate c (memOf s) acc (va + BitVec.ofNat 64 j)).reads, ∀ i < 8, pa ≠ d + i)

/-- The EXACT-footprint form of A1 (`InFootX`), satisfiable only at `TBI0 = 0` (D2473; kept to
state the D2157 contrast: under `TBI0 = 1` a tagged twin breaks it). Implies `WriteNoAlias`. -/
def WriteNoAliasX (s : State) (va : BitVec 64) (n : Nat) : Prop :=
  (∀ x : BitVec 64, x.getLsbD 55 = false → ∀ j < n, ∀ pa : Nat,
    el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa → el0ReadPA? s x = some pa →
      InFootX va n x) ∧
  (∀ j < n, ∀ pa : Nat, el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa →
    ∀ (y : BitVec 64) (c : Cfg) (acc : Access), cfgAt s y = some c →
      ∀ d ∈ (translate c (memOf s) acc y).reads, ¬ (d ≤ pa ∧ pa < d + 8)) ∧
  (∀ (x : BitVec 64) (pa : Nat), x.getLsbD 55 = false → el0ReadPA? s x = some pa →
    ∀ j < n, ∀ (c : Cfg) (acc : Access), cfgAt s (va + BitVec.ofNat 64 j) = some c →
      ∀ d ∈ (translate c (memOf s) acc (va + BitVec.ofNat 64 j)).reads, ∀ i < 8, pa ≠ d + i)

/-- **Write twin of `PlannedReadPost`** (btypenext's store lemmas produce it): registers unchanged
except as the caller's form says (here: unchanged by the call), and under `ReadDescDisjoint`
every low EL0-readable byte OUTSIDE the footprint is unchanged and every footprint byte reads
the stored data (little-endian). -/
def PlannedWritePost (s : State) (va : BitVec 64) (n : Nat) (data : BitVec (n * 8)) (t : State) :
    Prop :=
  t.regs = s.regs ∧
  (IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s → WriteNoAlias s va n →
    (∀ x : BitVec 64, x.getLsbD 55 = false → ¬ InFoot va n x →
      el0ReadByte? t x = el0ReadByte? s x) ∧
    ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (data.extractLsb' (8 * j) 8))

/-- **The card's memory view with own writes** (CardFrame rev 2, `CardOwnWrites = W ∪
StackScratch`, Doug 21:05Z): from the card's entry state `s0` to `s`, every low EL0-readable byte
outside the own-write set `Own` is unchanged. Flag-only cycles keep it; stores inside `Own` keep
it. -/
def OwnWritesView (s0 s : State) (Own : BitVec 64 → Prop) : Prop :=
  ∀ x : BitVec 64, x.getLsbD 55 = false → ¬ Own x → el0ReadByte? s x = el0ReadByte? s0 x

end CertiFFI.Card.Rules.Release.Export.KitMem
