/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Walk.ReadPresent
public import CertiFFI.Card.Entry.CallSafety.JointPathBlocks

/-! Does ONE kind of theorem, "from here the function returns with this value", carry
calls, loops and written structs together? `Comes` is `BranchValue.Ends` with a limit in place of the exact number of steps. -/
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Release.Export.KitMem (Untagged)
open Claim (Code only)
open Claim.Memory PathCall
set_option autoImplicit false

/-! ## 1. The one kind of theorem, and what can stand in front of it -/
section
variable {α : Type} {plan : AccessPlan} {E : Env} {scope : BitVec 64 → Prop} {R : α → State → Prop} {k m n : Nat} {u v : State} {a b : α}

/-- From `u` the function returns after at most `n` instructions, and then `R a` holds. `a` is the value of the model. -/
def Comes (plan : AccessPlan) (E : Env) (scope : BitVec 64 → Prop) (R : α → State → Prop) (n : Nat) (u : State) (a : α) : Prop :=
  ∃ j dst, j ≤ n ∧ Run E j u dst ∧ Recorded plan E scope j u dst ∧ dst.regs._PC = E.ret ∧ R a dst

/-- Any piece in front: a straight part, one side of a branch, or a whole call. -/
theorem Comes.after (rest : Comes plan E scope R m v a) (run : Run E k u v) (log : Recorded plan E scope k u v) (count : k + m ≤ n)
    (value : a = b) : Comes plan E scope R n u b := by
  subst value
  obtain ⟨j, dst, le, tail, tailLog, stop, post⟩ := rest
  exact ⟨k + j, dst, by omega, run.append tail, log.append tailLog, stop, post⟩

/-- What the block generators prove today is a special case. -/
theorem Comes.of (h : BranchValue.Ends plan E scope R n u a) : Comes plan E scope R n u a := by
  obtain ⟨dst, h⟩ := h
  exact ⟨n, dst, Nat.le_refl n, h⟩

/-- A loop head. `x` is all that changes in the loop: registers and contents of areas. While the head is proved, it may be used for every `y` with a
smaller `size`. So the blocks of the body are ordinary blocks; the way back uses this premise. Nested loops: use it twice. -/
theorem loop {σ : Type} (Head : σ → State → Prop) (size limit : σ → Nat) (value : σ → α)
    (visit : ∀ x, (∀ y, size y < size x → ∀ v, Head y v → Comes plan E scope R (limit y) v (value y)) →
      ∀ u, Head x u → Comes plan E scope R (limit x) u (value x)) :
    ∀ x u, Head x u → Comes plan E scope R (limit x) u (value x) :=
  fun x => WellFounded.induction (C := fun x => ∀ u, Head x u → Comes plan E scope R (limit x) u (value x)) (measure size).wf x visit

/-- At the entry: the form that `Works` with `steps = none` asks for. -/
theorem Comes.stops {s : State} {Done : State → Prop} (h : Comes plan E scope R n s a) (post : ∀ t, R a t → Done t) :
    Claim.Stops plan E s scope Done := by
  intro _ _
  obtain ⟨j, dst, _, run, log, stop, r⟩ := h
  exact ⟨j, dst, run, log, stop, post dst r⟩
end

/-! ## 2. What the caller knows about ITS areas after a call -/
variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {base target pc : BitVec 64} {t : Listing.Text} {width : Nat → Nat} {i k : Nat}
  {f : Code} {reaches : List Code} {s u v : State} {out w : StateSnap} {V : Bytes}

theorem plain {p : BitVec 64} {n j : Nat} (low : p.toNat + n ≤ 2^55) (hj : j < n) : Untagged (p + BitVec.ofNat 64 j) := by
  refine CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The permission to write goes on to the callee. -/
theorem writeAt {p : BitVec 64} {n : Nat} {fs : List Code} {next : BitVec 64} (enter : Entry E target pc s out v)
    (g : Access.WriteGrant E s p n) : Access.WriteGrant (only E fs next) v p n :=
  ⟨⟨g.low, fun j hj => enter.regs.walks.normal (g.normal j hj)⟩, fun j hj => (g.byte j hj).carry enter.regs.walks, g.inW⟩

/-- The caller's struct in x`r`, for a callee that updates it. `x` is what it holds NOW, also after stores of the caller. -/
abbrev handed (b : Block) (r : Nat) : Block := ⟨.reg r, b.size, b.align, b.parts, .update, false, b.loose⟩

theorem updateAt {b : Block} {r : Nat} {x₀ x : Contents b.parts} {fs : List Code} {next : BitVec 64} (enter : Entry E target pc s out v)
    (given : BlockGiven b E s x₀) (use : b.use = .update) (now : BlockHolds s b out.V x) (valid : Valid b.parts x) (inside : Inside b.size b.parts)
    (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = b.base s) (there : ∀ j < b.size, (out.V (b.base s + BitVec.ofNat 64 j)).isSome) :
    BlockGiven (handed b r) (only E fs next) v x := by
  have start : (handed b r).base v = b.base s := (enter.argAt ne 64).trans pointer
  have grant := (given.read (Or.inr use)).1
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_, valid⟩, fun _ => ?_⟩
  · rw [start]; exact given.some
  · rw [start]; exact given.low
  · rw [start]; exact given.aligned
  · rw [start]; exact grantAt enter grant.toNormal there
  · rw [start]; exact holdsAt enter given.low b.parts x inside now.parts
  · rw [start]; exact writeAt enter (given.write (by rw [use]; decide))

/-- After the call: the struct that was handed on holds what the callee's certificate says. -/
theorem updated {b : Block} {r : Nat} {x y : Contents b.parts} (enter : Entry E target pc s out v) (low : (b.base s).toNat + b.size ≤ 2^55)
    (inside : Inside b.size b.parts) (now : BlockHolds s b out.V x) (ne : r ≠ 30) (pointer : Claim.reg 64 out.g r = b.base s)
    (seen : ∀ q, Untagged q → w.V q = V q) (after : WrittenBlock v (handed b r) V y) : BlockHolds s b w.V y := by
  have start : (handed b r).base v = b.base s := (enter.argAt ne 64).trans pointer
  obtain ⟨holds, _, padding⟩ := after
  rw [start] at holds padding
  refine ⟨Holds.carry (fun j hj => seen _ (plain low hj)) b.parts y inside holds, fun tight j hj pad => ?_⟩
  exact (seen _ (plain low hj)).trans ((padding tight j hj pad).trans ((enter.memoryAt (plain low hj)).trans (now.padding tight j hj pad)))

/-- After the call: a struct that lies apart from all that the callee may write is as it was. -/
theorem untouched {b : Block} {x : Contents b.parts} {all : List Area} (inside : Inside b.size b.parts) (now : BlockHolds s b out.V x)
    (others : ∀ q, (∀ a ∈ all, a.written = true → ¬ Claim.bytes a.start a.size q) → w.V q = out.V q)
    (apart : ∀ a ∈ all, a.written = true → ∀ j < b.size, ¬ Claim.bytes a.start a.size (b.base s + BitVec.ofNat 64 j)) :
    BlockHolds s b w.V x := by
  have same : Versions.SameOn out.V w.V (b.base s) b.size := fun j hj => others _ fun a m wr => apart a m wr j hj
  exact ⟨Holds.carry same b.parts x inside now.parts, fun tight j hj pad => (same j hj).trans (now.padding tight j hj pad)⟩

/-- After the call: nothing outside the caller's own written areas has changed, if what the callee may write lies inside them. -/
theorem outside {mine all : List Area} (now : OthersUnchanged s mine out.V)
    (others : ∀ q, (∀ a ∈ all, a.written = true → ¬ Claim.bytes a.start a.size q) → w.V q = out.V q)
    (sub : ∀ a ∈ all, a.written = true → ∀ q, Claim.bytes a.start a.size q → ∃ c ∈ mine, c.written = true ∧ Claim.bytes c.start c.size q) :
    OthersUnchanged s mine w.V := by
  intro q far
  refine (others q fun a m wr h => ?_).trans (now q far)
  obtain ⟨c, mem, cw, hc⟩ := sub a m wr q h
  exact far c mem cw hc

/-! ## 3. Cut points of a caller whose body calls a function that writes the caller's struct
Memory that was readable stays readable, and what holds at a cut point. -/
section
variable {b : Block} {r kept : Nat} {steps : State → Ins [handed b r] → Rows [] → Nat} {most : Nat}
  {value : State → Ins [handed b r] → Rows [] → BitVec 64 × Outs [handed b r] × Results []}

/-- Memory that was readable at the entry is readable at each later snapshot, whatever was written since. -/
theorem present {p pc₀ : BitVec 64} {n : Nat} (first : At E pc₀ s) (grant : Access.ReadGrant s p n) (snap : atSnap s out u) :
    ∀ j < n, (out.V (p + BitVec.ofNat 64 j)).isSome := by
  intro j hj
  obtain ⟨_, _, _, cur⟩ := first
  rw [← snap.2.2.2.2 _ (plain grant.low hj)]
  exact snap.1.readPresent cur.sep (plain grant.low hj) (grant.present j hj)

/-- What holds at one cut point of the caller: where it is, what the struct holds, what is unchanged, and `Regs` for registers and SP. -/
def Cut (E : Env) (s : State) (b : Block) (mine : List Area) (pc : BitVec 64) (x : Contents b.parts) (Regs : StateSnap → Prop) (u : State) : Prop :=
  ∃ out k, At E pc u ∧ Run E k s u ∧ atSnap s out u ∧ BlockHolds s b out.V x ∧ OthersUnchanged s mine out.V ∧ Regs out
end
end CertiFFI.Card.Entry.CallSafety.Joint
end
