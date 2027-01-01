/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimBothTold
import CertiFFI.Card.Entry.CallSafety.JointClaimMoves

/-! An author may prove something about the example for ANY header, as docs/by-hand/examples/cell does (`parts`). For a function that is called first, nothing was lent before, so the four
examples are built from the parts that the claim names, and from nothing else. If a function of the header lends memory, `check` asks for the form `…Lending`, which carries more: what was lent before is as the claim assumes it (`carries`). Before the first call that is nothing (`none_before`). -/
namespace CertiFFI.Card.Tests.JointClaim.AnyHeader
open CertiFFI.Card.Entry IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
set_option autoImplicit false

variable {H : Header} {k : Nat} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)}
  {base : BitVec 64} {plan : AccessPlan} {E : Env} {s v : State} {own : Own} {hid : Hidden H.guard} {m : H.Held} {a : Assumption} {x : a.says.Model} {how : How} {z : Size} {al : Align} {p : BitVec 64}

theorem gives (ready : H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m) (came : H.ComesTo models base E s (own.calm own.comes) k a x how [] v)
    (out : a.outside = .system (.gives z al)) (fit : Fitting E (own.bytes []) own.errno v p (z.of v) al) : H.ExampleGives k models allowed stack handed :=
  ⟨base, plan, E, s, own, hid, m, ready, a, x, how, [], v, z, al, p, came, fun _ mem => absurd mem List.not_mem_nil, out, fit⟩

theorem gives_beside (ready : H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m) (came : H.ComesTo models base E s (own.calm own.comes) k a x how [] v)
    (out : a.outside = .system (.gives z al)) (fit : Fitting E (own.bytes []) own.errno v p (z.of v) al) (none_ : ∀ q, Claim.bytes p (max 1 (z.of v)) q → ¬ H.Slot base q) :
    H.ExampleGivesBeside k models allowed stack handed :=
  ⟨base, plan, E, s, own, hid, m, ready, a, x, how, [], v, z, al, p, came, fun _ mem => absurd mem List.not_mem_nil, out, fit, none_⟩

theorem moves {r : Nat} (ready : H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m) (came : H.ComesTo models base E s own k a x how [] v)
    (out : a.outside = .system (.moves r z al)) (real : arg 64 v r ≠ 0#64)
    (fit : Fitting E (fun q => own.bytes [] q ∨ own.Block [] (arg 64 v r) q) own.errno v p (z.of v) al) : H.ExampleMoves k models allowed stack handed :=
  ⟨base, plan, E, s, own, hid, m, ready, a, x, how, [], v, r, z, al, p, came, trivial, out, real, fit⟩

theorem told {may : List Place} {align : Nat} (ready : H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m) (came : H.ComesTo models base E s own k a x how [] v)
    (out : a.outside = .system (.told may align)) (deal : a.says.CanDeal E base own [] v align x) : H.ExampleTold k models allowed stack handed :=
  ⟨base, plan, E, s, own, hid, m, ready, a, x, how, [], v, may, align, came, trivial, out, deal⟩

/-- Before the first call nothing was lent. -/
theorem none_before {own : Own} {writes : History → BitVec 64 → Prop} : H.LentBefore own writes [] := fun _ _ suf => absurd (List.suffix_nil.mp suf) (List.cons_ne_nil _ _)

/-- All four forms `…Lending` are an `InOneCallLending`, and each carries this about ALL calls before. -/
theorem carries {load : Load} {which : Own → Own} {shown : BitVec 64 → Env → State → Own → (a : Assumption) → a.says.Model → How → History → State → Prop}
    (ex : H.InOneCallLending allowed stack handed load which shown) :
    ∃ (base : BitVec 64) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held) (a : Assumption) (x : a.says.Model) (how : How) (h : History) (v : State), shown base E s own a x how h v ∧
      ∀ c k, (c :: k) <:+ h → ∀ a, H.assumed[c.number]? = some a → ∀ b ∈ a.lent c.back,
        LentWell (which own) (c :: k) (H.writes (which own) (H.allAreas base s hid (stack (H.seen s) m) m ++ H.errnoArea own) (H.handed (handed (H.seen s) m)) (c :: k)) c.back b :=
  let ⟨base, _, E, s, own, hid, m, _, a, x, how, h, v, is, lent⟩ := ex
  ⟨base, E, s, own, hid, m, a, x, how, h, v, is, lent⟩
end CertiFFI.Card.Tests.JointClaim.AnyHeader
