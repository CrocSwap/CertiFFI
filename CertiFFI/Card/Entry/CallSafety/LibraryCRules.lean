/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LibraryC
public import CertiFFI.Card.Entry.CallSafety.LibraryByHand

/-! Step rules for the eight C library contracts in LibraryC.lean, in the form of
`Reached.memcpy`, `Reached.memset`, and `Reached.memcmp` in `LibraryByHand.lean`.
A proof made with these rules is CONDITIONAL on `AssumedAt (C.NAME L) ...`. `L` is the memory of the library itself, `errno` in it:
nothing is known about these bytes behind a call. -/
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
open CertiFFI.Card.Entry.CallSafety.Claim.Library
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## Areas, seen from the caller (non-null and apart from `L`) -/

/-- `xs` stands in memory from `p` on when the BL is reached: non-null, readable, outside the
callee's stack, and outside `L`. -/
structure Source (L : C.Bytes) (s : State) (room : Nat) (out : StateSnap) (p : BitVec 64) (xs : List (BitVec 8)) : Prop where
  some : p ≠ 0#64
  source : Library.Source s room out p xs
  away : ∀ i < xs.length, ¬ L (p + BitVec.ofNat 64 i)

/-- The `n` bytes from `p` on may be written when the BL is reached: non-null, writable, outside
the callee's stack, and outside `L`. -/
structure Dest (L : C.Bytes) (E : Env) (s : State) (room : Nat) (out : StateSnap) (p : BitVec 64) (n : Nat) : Prop where
  some : p ≠ 0#64
  target : Library.Target E s room out p n
  away : ∀ i < n, ¬ L (p + BitVec.ofNat 64 i)

theorem Source.lent {E : Env} {target pc : BitVec 64} {s v : State} {room : Nat} {out : StateSnap}
    {L : C.Bytes} {p : BitVec 64} {xs : List (BitVec 8)}
    (h : C.Source L s room out p xs) (enter : PathCall.Entry E target pc s out v) : C.Lent L room v p xs :=
  ⟨h.some, h.source.area enter, h.away⟩

theorem Dest.targetOf {E : Env} {target pc : BitVec 64} {s v : State} {room : Nat} {out : StateSnap}
    {L : C.Bytes} {p : BitVec 64} {n : Nat}
    (h : C.Dest L E s room out p n) (enter : PathCall.Entry E target pc s out v) : C.Target L room E v p n :=
  ⟨h.some, h.target.space enter, h.away⟩

theorem Source.ofEntry {F room : Nat} {s : State} {out : StateSnap} {L : C.Bytes} {p : BitVec 64} {xs : List (BitVec 8)}
    (h : C.Lent L (F + room) s p xs) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (far : ∀ q, ¬ Library.Stack (F + room) s q → out.V q = memory s q) : C.Source L s room out p xs :=
  ⟨h.some, Library.Source.ofEntry h.area sp far, h.away⟩

theorem Dest.ofEntry {F room : Nat} {E : Env} {s : State} {out : StateSnap} {L : C.Bytes} {p : BitVec 64} {n : Nat}
    (h : C.Target L (F + room) E s p n) (sp : out.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F) : C.Dest L E s room out p n :=
  ⟨h.some, Library.Target.ofEntry h.space sp, h.away⟩

/-! ## The eight step rules -/

section
variable {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {library : List (BitVec 64)}
  {s : State} {pc target : BitVec 64} {out : StateSnap} {room : Nat} {sites : List (BitVec 64)}
variable (good : E.Safe) (det : CodeDet E.code) (listed : pc ∈ sites)
  (site : Site plan E library s pc target room out) (here : Reached plan E scope library s pc out)
include good det listed site here

/-- `strlen(x0)`: returns `xs.length` in `x0`. No byte outside `L` and the callee's stack changes. -/
theorem Reached.strlen {L : C.Bytes} {xs : List (BitVec 8)}
    (assume : AssumedAt (C.strlen L) E room s target sites)
    (nz : NoZero xs) (src : C.Source L s room out out.g[0] (xs ++ [0#8])) :
    ∃ w, w.g[0] = BitVec.ofNat 64 xs.length ∧
      Behind room out L w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show C.Lent L room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact src.lent ent)
  obtain ⟨v, d, w, enter, gives, regs, _, behind, there⟩ :=
    here.call good det assume listed site fun v ent => ⟨xs, nz, one ent⟩
  have g : d.regs.gpr[0] = BitVec.ofNat 64 xs.length := gives xs nz (one enter).area.none
  exact ⟨w, by rw [regs]; exact g, behind, there⟩

/-- `strcmp(x0, x1)`: only the sign of `w0` is known behind it; of the upper half of `x0` nothing.
No byte outside `L` and the callee's stack changes. -/
theorem Reached.strcmp {L : C.Bytes} {xs ys : List (BitVec 8)}
    (assume : AssumedAt (C.strcmp L) E room s target sites)
    (nx : NoZero xs) (ny : NoZero ys)
    (first : C.Source L s room out out.g[0] (xs ++ [0#8]))
    (second : C.Source L s room out out.g[1] (ys ++ [0#8])) :
    ∃ w, ((w.g[0].setWidth 32).toInt = 0 ↔ xs = ys) ∧
      ((w.g[0].setWidth 32).toInt < 0 ↔ List.Lex (fun a b => a.toNat < b.toNat) xs ys) ∧
      Behind room out L w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show C.Lent L room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact first.lent ent)
  have two := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show C.Lent L room v v.regs.gpr[1] (ys ++ [0#8]) by rw [a1 ent]; exact second.lent ent)
  obtain ⟨v, d, w, enter, gives, regs, _, behind, there⟩ :=
    here.call good det assume listed site fun v ent => ⟨xs, ys, nx, ny, one ent, two ent⟩
  have g : Order d xs ys := gives xs ys nx ny (one enter).area.none (two enter).area.none
  exact ⟨w, by rw [regs]; exact g.equal, by rw [regs]; exact g.less, behind, there⟩

/-- `strchr(x0, x1)`: returns the first address of the lowest byte of `x1` in `xs ++ [0#8]`, or `0`.
No byte outside `L` and the callee's stack changes. -/
theorem Reached.strchr {L : C.Bytes} {xs : List (BitVec 8)}
    (assume : AssumedAt (C.strchr L) E room s target sites)
    (nz : NoZero xs) (src : C.Source L s room out out.g[0] (xs ++ [0#8])) :
    ∃ w, w.g[0] = firstAt out.g[0] (out.g[1].setWidth 8) (xs ++ [0#8]) ∧
      Behind room out L w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show C.Lent L room v v.regs.gpr[0] (xs ++ [0#8]) by rw [a0 ent]; exact src.lent ent)
  obtain ⟨v, d, w, enter, gives, regs, _, behind, there⟩ :=
    here.call good det assume listed site fun v ent => ⟨xs, nz, one ent⟩
  have g : d.regs.gpr[0] = firstAt v.regs.gpr[0] (v.regs.gpr[1].setWidth 8) (xs ++ [0#8]) :=
    gives xs nz (one enter).area.none
  rw [a0 enter, a1 enter] at g
  exact ⟨w, by rw [regs]; exact g, behind, there⟩

/-- `memcmp(x0, x1, x2)`: only the sign of `w0` is known behind it; of the upper half of `x0` nothing.
No byte outside `L` and the callee's stack changes. -/
theorem Reached.memcmp {L : C.Bytes} {xs ys : List (BitVec 8)}
    (assume : AssumedAt (C.memcmp L) E room s target sites)
    (count : out.g[2].toNat = xs.length) (long : ys.length = xs.length)
    (first : C.Source L s room out out.g[0] xs) (second : C.Source L s room out out.g[1] ys) :
    ∃ w, ((w.g[0].setWidth 32).toInt = 0 ↔ xs = ys) ∧
      ((w.g[0].setWidth 32).toInt < 0 ↔ List.Lex (fun a b => a.toNat < b.toNat) xs ys) ∧
      Behind room out L w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  have one := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show C.Lent L room v v.regs.gpr[0] xs by rw [a0 ent]; exact first.lent ent)
  have two := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show C.Lent L room v v.regs.gpr[1] ys by rw [a1 ent]; exact second.lent ent)
  have len := fun {v} (ent : PathCall.Entry E target pc s out v) =>
    (show xs.length = v.regs.gpr[2].toNat by rw [a2 ent]; exact count.symm)
  obtain ⟨v, d, w, enter, gives, regs, _, behind, there⟩ :=
    here.call good det assume listed site fun v ent => ⟨xs, ys, len ent, long.trans (len ent), one ent, two ent⟩
  have g : Order d xs ys := gives xs ys (one enter).area.none (two enter).area.none (len enter) (long.trans (len enter))
  exact ⟨w, by rw [regs]; exact g.equal, by rw [regs]; exact g.less, behind, there⟩

/-- `memmove(x0, x1, x2)`: source and target may overlap. Behind it the target holds `xs` (the bytes
that stood at `x1` before the call), `x0` is as before, and no byte outside target, `L`, and the
callee's stack changes. -/
theorem Reached.memmove {L : C.Bytes} {xs : List (BitVec 8)}
    (assume : AssumedAt (C.memmove L) E room s target sites)
    (count : out.g[2].toNat = xs.length)
    (source : C.Source L s room out out.g[1] xs)
    (dest : C.Dest L E s room out out.g[0] xs.length) :
    ∃ w, w.g[0] = out.g[0] ∧ (∀ i (h : i < xs.length), w.V (out.g[0] + BitVec.ofNat 64 i) = some xs[i]) ∧
      Behind room out (Writes L out.g[0] xs.length) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  obtain ⟨v, d, w, enter, gives, regs, mem, behind, there⟩ := here.call good det assume listed site fun v ent => by
    have len : v.regs.gpr[2].toNat = xs.length := by rw [a2 ent]; exact count
    have src : C.Lent L room v v.regs.gpr[1] xs := by rw [a1 ent]; exact source.lent ent
    have dst : C.Target L room E v v.regs.gpr[0] v.regs.gpr[2].toNat := by rw [a0 ent, len]; exact dest.targetOf ent
    exact ⟨⟨xs, len.symm, src⟩, dst⟩
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧
      ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = memory v (v.regs.gpr[1] + BitVec.ofNat 64 i) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : (C.memmove L).Changes v = Writes L out.g[0] xs.length := by
    show Writes L v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  refine ⟨w, by rw [regs]; exact g.1, fun i hi => ?_, changes ▸ behind, there⟩
  exact (mem _ (untagged_at dest.target.low hi)).trans ((g.2 i hi).trans ((source.source.area enter).byte hi))

/-- `memcpy(x0, x1, x2)`: as `memmove`, with `apart` guaranteeing source and target share no byte. -/
theorem Reached.memcpy {L : C.Bytes} {xs : List (BitVec 8)}
    (assume : AssumedAt (C.memcpy L) E room s target sites)
    (count : out.g[2].toNat = xs.length)
    (source : C.Source L s room out out.g[1] xs)
    (dest : C.Dest L E s room out out.g[0] xs.length)
    (apart : ∀ i < xs.length, ∀ j < xs.length, out.g[0] + BitVec.ofNat 64 i ≠ out.g[1] + BitVec.ofNat 64 j) :
    ∃ w, w.g[0] = out.g[0] ∧ (∀ i (h : i < xs.length), w.V (out.g[0] + BitVec.ofNat 64 i) = some xs[i]) ∧
      Behind room out (Writes L out.g[0] xs.length) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  obtain ⟨v, d, w, enter, gives, regs, mem, behind, there⟩ := here.call good det assume listed site fun v ent => by
    have len : v.regs.gpr[2].toNat = xs.length := by rw [a2 ent]; exact count
    have src : C.Lent L room v v.regs.gpr[1] xs := by rw [a1 ent]; exact source.lent ent
    have dst : C.Target L room E v v.regs.gpr[0] v.regs.gpr[2].toNat := by rw [a0 ent, len]; exact dest.targetOf ent
    have far : ∀ i < v.regs.gpr[2].toNat, ∀ j < v.regs.gpr[2].toNat,
        v.regs.gpr[0] + BitVec.ofNat 64 i ≠ v.regs.gpr[1] + BitVec.ofNat 64 j := by
      rw [a0 ent, a1 ent, len]; exact apart
    exact ⟨⟨⟨xs, len.symm, src⟩, dst⟩, far⟩
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧
      ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = memory v (v.regs.gpr[1] + BitVec.ofNat 64 i) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : (C.memcpy L).Changes v = Writes L out.g[0] xs.length := by
    show Writes L v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  refine ⟨w, by rw [regs]; exact g.1, fun i hi => ?_, changes ▸ behind, there⟩
  exact (mem _ (untagged_at dest.target.low hi)).trans ((g.2 i hi).trans ((source.source.area enter).byte hi))

/-- `memset(x0, x1, x2)`: behind it each byte of the target is the lowest byte of `x1`, `x0` is as
before, and no byte outside target, `L`, and the callee's stack changes. -/
theorem Reached.memset {L : C.Bytes} {n : Nat}
    (assume : AssumedAt (C.memset L) E room s target sites)
    (count : out.g[2].toNat = n)
    (dest : C.Dest L E s room out out.g[0] n) :
    ∃ w, w.g[0] = out.g[0] ∧ (∀ i < n, w.V (out.g[0] + BitVec.ofNat 64 i) = some (out.g[1].setWidth 8)) ∧
      Behind room out (Writes L out.g[0] n) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  have a0 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 0 (by decide) (by decide)
  have a1 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 1 (by decide) (by decide)
  have a2 := fun {v} (ent : PathCall.Entry E target pc s out v) => ent.regs.regs 2 (by decide) (by decide)
  obtain ⟨v, d, w, enter, gives, regs, mem, behind, there⟩ := here.call good det assume listed site fun v ent => by
    show C.Target L room E v v.regs.gpr[0] v.regs.gpr[2].toNat
    rw [a0 ent, a2 ent, count]; exact dest.targetOf ent
  have g : d.regs.gpr[0] = v.regs.gpr[0] ∧
      ∀ i < v.regs.gpr[2].toNat, memory d (v.regs.gpr[0] + BitVec.ofNat 64 i) = some (v.regs.gpr[1].setWidth 8) := gives
  rw [a0 enter, a1 enter, a2 enter, count] at g
  have changes : (C.memset L).Changes v = Writes L out.g[0] n := by
    show Writes L v.regs.gpr[0] v.regs.gpr[2].toNat = _
    rw [a0 enter, a2 enter, count]
  exact ⟨w, by rw [regs]; exact g.1, fun i hi => (mem _ (untagged_at dest.target.low hi)).trans (g.2 i hi), changes ▸ behind, there⟩

/-- `__errno_location()`: returns `e` in `x0`. The four bytes there lie in `L` and stay as they are. No byte outside the rest of `L` and the callee's stack changes. -/
theorem Reached.errnoLocation {L : C.Bytes} {e : BitVec 64}
    (assume : AssumedAt (C.errnoLocation L e) E room s target sites) :
    ∃ w, w.g[0] = e ∧ (∀ q, InFootX e 4 q → L q) ∧
      Behind room out (fun q => L q ∧ ¬ InFootX e 4 q) w ∧ Reached plan E scope library s (pc + 4#64) w := by
  obtain ⟨_, d, w, _, gives, regs, _, behind, there⟩ :=
    here.call good det assume listed site fun _ _ => trivial
  exact ⟨w, by rw [regs]; exact gives.1, gives.2, behind, there⟩

end

end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
