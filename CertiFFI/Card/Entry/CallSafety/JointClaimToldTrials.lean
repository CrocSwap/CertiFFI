/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimTold
/-! # Small trials of `Header.ExampleTold`
Only about the definitions: which history lets a block go to a helper, and which doesn't. No program stands behind them; that comes when the walk rules stand over this claim. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint.ToldTrials
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
variable {own : Own} {h : History} {c : Call} {v : State}

/-- (a) malloc, then a helper that takes THIS block back: what the helper asks for is there. -/
theorem malloc_then_helper {z : Size} {r align : Nat} (goes : own.GoesOn h c (.system (.gives z))) (got : arg 64 c.back 0 ≠ 0)
    (inside : ∀ q, own.bytes h q → own.whole q) (same : arg 64 v r = arg 64 c.back 0) : own.OwesBlock (c :: h) v (.system (.told [.reg r] align)) := by
  rcases goes with ⟨zero, _⟩ | ⟨m, new⟩
  · exact absurd zero got
  refine ⟨fun x mx => .inr ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp mx
    change own.Ours (c :: h) (arg 64 v r)
    rw [same]
    exact ⟨m, (new.given _ _).mpr (.inr ⟨rfl, rfl⟩), fun q hq => inside q (new.outOf q hq)⟩
  · exact List.Pairwise.filter _ (List.pairwise_singleton _ _)

/-- (b) A helper with system calls and without blocks, then `.told`: what can be given out, and what is ours, is as before. -/
theorem after_plain {E : Env} {align : Nat} {gone : List (BitVec 64)} {bs : List (BitVec 64 × Nat)} (goes : own.GoesOn h c (.system .none)) :
    (FittingAll E (fun q => own.bytes h q ∨ ∃ p ∈ gone, own.Block h p q) own.errno v align bs →
      FittingAll E (fun q => own.bytes (c :: h) q ∨ ∃ p ∈ gone, own.Block (c :: h) p q) own.errno v align bs) ∧ ∀ p, own.Ours h p → own.Ours (c :: h) p := by
  obtain ⟨bytes, given⟩ : own.Same h (c :: h) := goes
  refine ⟨fun f => ⟨fun b mb => ?_, f.apart⟩, fun p ⟨m, g, w⟩ => ⟨m, (given p m).mpr g, w⟩⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := f.each b mb
  refine ⟨a1, a2, a3, a4, a5, fun q hq => ?_⟩
  obtain ⟨from_, rest⟩ := a6 q hq
  refine ⟨?_, rest⟩
  rcases from_ with l | ⟨p, mp, m, g, i⟩
  · exact .inl ((bytes q).mpr l)
  · exact .inr ⟨p, mp, m, (given p m).mpr g, i⟩

theorem Picks.one : ∀ {l : List Assumption} {ms : Models l} {k : Nat} {a b : Assumption} {x : a.says.Model} {y : b.says.Model},
    Picks l ms k a x → Picks l ms k b y → (⟨a, x⟩ : (a : Assumption) × a.says.Model) = ⟨b, y⟩
  | _, _, _, _, _, _, _, .here, .here => rfl
  | _, _, _, _, _, _, _, .there p, .there q => Picks.one p q

/-- (c) The first helper answered something that its model forbids: no example has this history. -/
theorem forbidden_answer {H : Header} {models : Models H.assumed} {base : BitVec 64} {E : Env} {s : State} {b : Assumption} {x : b.says.Model}
    (pick : Picks H.assumed models c.number b x) (wrong : ¬ b.says.Fits base own h c.first c.back c.dealt x) : ¬ H.Answered models base E s own (c :: h) := by
  rintro ⟨_, b', x', pick', _, _, _, _, fits⟩
  cases Picks.one pick pick'
  exact wrong fits

/-- (c) A block that a helper has taken back can't go to a helper again, unless it was given out anew. -/
theorem gone_twice {may : List Place} {r align align' : Nat} (goes : own.GoesOn h c (.system (.told may align))) (gone : arg 64 v r ∈ c.dealt.gone)
    (new : ∀ b ∈ c.dealt.new, b.1 ≠ arg 64 v r) : ¬ own.OwesBlock (c :: h) v (.system (.told [.reg r] align')) := by
  obtain ⟨_, places, ⟨bs, list, all⟩, _⟩ := goes
  rintro ⟨ours, _⟩
  rcases ours (.reg r) (List.mem_singleton.mpr rfl) with zero | ⟨m, g, _⟩
  · exact (places _ gone).1 zero
  · rcases (all.given _ _).mp g with ⟨_, not⟩ | ⟨b, mb, e, _⟩
    · exact not gone
    · exact new (b.1, b.2.1) (list ▸ List.mem_map.mpr ⟨b, mb, rfl⟩) e

/-- (c) The same after `free`. -/
theorem freed_then_helper {r r' align : Nat} (goes : own.GoesOn h c (.system (.takes r))) (nz : arg 64 c.first r ≠ 0) (same : arg 64 v r' = arg 64 c.first r) :
    ¬ own.OwesBlock (c :: h) v (.system (.told [.reg r'] align)) := by
  obtain ⟨_, given⟩ := goes.2 nz
  rintro ⟨ours, _⟩
  rcases ours (.reg r') (List.mem_singleton.mpr rfl) with zero | ⟨m, g, _⟩
  · exact nz (same ▸ zero)
  · exact ((given _ _).mp g).2 same
end CertiFFI.Card.Entry.CallSafety.Claim.Joint.ToldTrials
end
