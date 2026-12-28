# SPDX-License-Identifier: Apache-2.0
"""Read and write proof fragments for fixed 32-bit arrays."""


def types(a):
    return f"""
open StoreLoop Versions

abbrev Request := List (BitVec 32)
def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩
abbrev ptr (s : State) := s.regs.gpr[{a.target}]
def lane (xs : Request) (i : Nat) := xs[i]?.getD 0
def scope (s : State) (q : BitVec 64) : Prop :=
  ∃ j < {4*a.count}, q = ptr s + BitVec.ofNat 64 j

structure Input (E : Env) (s : State) (xs : Request) : Prop where
  len : xs.length = {a.count}
  low : (ptr s).toNat + {4*a.count} ≤ 2^55
  aligned : (ptr s).toNat % 4 = 0
  words : Words (initial s).V (ptr s) 4 xs
  grant : ∀ i n : Nat, i + n ≤ {4*a.count} → (n = 4 ∨ n = 8) → i % 4 = 0 →
    WriteNormalOK E s (ptr s + BitVec.ofNat 64 i) n

variable {{E : Env}} {{s : State}} {{xs : Request}}

theorem Input.span (inp : Input E s xs) (i n : Nat) (hi : i+n ≤ {4*a.count})
    (align : i % 4 = 0) : SpanAt (scope s) (ptr s + BitVec.ofNat 64 i) n 4 := by
  have lim := inp.low
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have h := inp.aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · intro j hj
    exact ⟨i+j,by omega,by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

private theorem combine {{V : Bytes}} {{p : BitVec 64}} {{x y : BitVec 32}}
    (lo : wordView V p 4 x) (hi : wordView V (p+4#64) 4 y) :
    wordView V p 8 (Pair32.pair8 x y) := by
  have split (z : BitVec 64) (offset : Nat) (j : Nat) (hj : j < 4) :
      (z.extractLsb' (8*offset) 32).extractLsb' (8*j) 8 =
      z.extractLsb' (8*(offset+j)) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb', show 8*j+k < 32 by omega,
      decide_true, Bool.true_and, Nat.mul_add, Nat.add_assoc]
  have a : (Pair32.pair8 x y).extractLsb' 0 32 = x := BitVec.extractLsb'_append_eq_right
  have b : (Pair32.pair8 x y).extractLsb' 32 32 = y := BitVec.extractLsb'_append_eq_left
  intro j hj
  change V _ = some ((Pair32.pair8 x y).extractLsb' (8*j) 8)
  by_cases h : j < 4
  · have e := split (Pair32.pair8 x y) 0 j h
    rw [Nat.mul_zero, a, Nat.zero_add] at e
    rw [← e]; exact lo j h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
    rw [← split _ 4 k (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
    change _ = some (((Pair32.pair8 x y).extractLsb' 32 32).extractLsb' (8*k) 8)
    rw [b]; exact hi k (by omega)

private theorem storeVal (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 32 r (IsaWitness.Release.Export.KitL1.onGpr g) = WordResult.low g[r.toNat] := by
  simp only [IsaWitness.Forms.Impl.LdstKit.storeData, Nat.ne_of_lt hr, ↓reduceIte, IsaWitness.Release.Export.KitL1.onGpr,
    Vector.getElem?_eq_getElem hr, Option.getD_some]
  rfl

private theorem extendFrame {{V U T : Bytes}} {{p : BitVec 64}} {{n : Nat}}
    (old : Effect V U p n) (i k : Nat) (inRange : i+k ≤ n) (low : p.toNat+n ≤ 2^55)
    (step : Effect U T (p + BitVec.ofNat 64 i) k) : Effect V T p n := by
  intro q h
  refine (step q ?_).trans (old q h)
  rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 18 ≤ j → g[j] = s.regs.gpr[j]

def Done (s : State) (ys : Request) (u : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V u ∧ Same s g ∧
    WordOutput (initial s).V V (ptr s) 4 {a.count} ys
"""


def transfer(step, pre, simp):
    j = step.word
    rn, width, regs, off, wb = step.access
    size = len(regs) * width
    ptr = f"(ptr s + BitVec.ofNat 64 {off})"
    address = f"(baseOf {pre}.g {pre}.sp {rn} + BitVec.ofInt 64 ({off}))"
    facts = [f"have addr{j} : {address} = {ptr} := by",
             f"  change {pre}.g[{rn}] + BitVec.ofNat 64 {off} = _",
             f"  simp [{simp}, ptr]",
             f"have span{j} : SpanAt (scope s) {address} {size} 4 := by",
             f"  rw [addr{j}]; exact inp.span {off} {size} (by decide) (by decide)",
             f"have grant{j} := inp.grant {off} {size} (by decide) (by decide) (by decide)"]
    args = []
    if step.tag.startswith("st"):
        facts += [f"have perm{j} : WriteNormalOK E s {address} {size} := by",
                  f"  rw [addr{j}]; exact grant{j}"]
    else:
        args = [f"lo{j}", f"hi{j}"] if size == 8 else [f"d{j}"]
        for k, name in enumerate(args):
            index = off // width + k
            facts += [f"let {name} := lane xs {index}",
                      f"have read{name} := inp.words {index} (by rw [inp.len]; decide)"]
        data = f"(Pair32.pair8 lo{j} hi{j})" if size == 8 else args[0]
        view = (f"combine (p := {ptr}) readlo{j} (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact readhi{j})"
                if size == 8 else f"read{args[0]}")
        facts += [f"have perm{j} : ReadOK s {pre}.V {address} {size} {data} := by",
                  f"  rw [addr{j}]; refine ⟨?_,grant{j}.normal,grant{j}.access.low⟩",
                  f"  exact {view}"]
    return facts, args, address


def store(step, pre, nxt, address, values, simp, previous):
    j = step.word
    _, width, regs, off, _ = step.access
    size = width * len(regs)
    operands = [f"(WordResult.low {values[r]})" for r in regs]
    data = f"(IsaWitness.Release.Export.KitStp.stpLEW {' '.join(operands)})" if size == 8 else operands[0]
    facts = [f"have eq{j} : {nxt}.g = {pre}.g := rfl"]
    for r in sorted(set(regs)):
        facts += [f"have data{j}_{r} : IsaWitness.Forms.Impl.LdstKit.storeData 32 {r} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g) =",
                  f"    WordResult.low {values[r]} := by",
                  f"  rw [storeVal _ _ (by decide)]; simp [{simp}]"]
    words = [f"(IsaWitness.Forms.Impl.LdstKit.storeData 32 {r} (IsaWitness.Release.Export.KitL1.onGpr {pre}.g))" for r in regs]
    raw = f"(IsaWitness.Release.Export.KitStp.stpLEW {' '.join(words)})" if size == 8 else words[0]
    rewrites = ", ".join(f"data{j}_{r}" for r in sorted(set(regs)))
    facts += [f"have effect{j} : Effect {pre}.V {nxt}.V (ptr s + BitVec.ofNat 64 {off}) {size} ∧",
              f"    wordView {nxt}.V (ptr s + BitVec.ofNat 64 {off}) {size} {data} := by",
              f"  have e : {nxt}.V = patch {pre}.V {address} {size}",
              f"      (fun i => {raw}.extractLsb' (8 * i) 8) := rfl",
              f"  rw [e,addr{j},{rewrites}]",
              f"  exact ⟨Effect.ofWord _ _ _ _, wordView.ofPatch _ _ _ _ (by decide)⟩",
              f"have frame{j} := extendFrame {previous} {off} {size} (by decide) inp.low effect{j}.1"]
    for k, value in enumerate(operands):
        pos = off + k * width
        facts += [f"have lane{pos} : wordView {nxt}.V (ptr s + BitVec.ofNat 64 {pos}) 4 {value} := by"]
        if size == 8:
            rule = "hi" if k else "lo"
            facts += [f"  exact effect{j}.2.atOffset (base := ptr s) (off := {off}) rfl {k*width} 4",
                      f"    (by decide) (KitStp.stpLEW_{rule} _ _)"]
        else:
            facts += [f"  exact effect{j}.2"]
    return facts, operands
