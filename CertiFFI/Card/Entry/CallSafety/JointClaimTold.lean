/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimGives
/-! # The example of a function that deals with blocks by its own description
As `Header.ExampleGives`, for `.told`. `Fair` holds, too, for a model whose answers with a block are impossible (address 0, two blocks on one place). Then the assumption is false for every real library that gives a block. So the author shows ONE call and ONE memory of the library in which such an answer fits.
`BothTold` is proved in JointClaimBothTold.lean: in that call, with one memory of the library in which all assumptions about functions with system calls hold, both answers can come: one without a new block, and one with.
BEFORE THE CALL OF THE EXAMPLE other functions may have come back, also ones with system calls: malloc, or another helper. For each of them the author shows the answer in `Header.Answered`: it is as described, and the library's memory `own` has gone on over it as the claim says. So the helper can get a block that malloc has given out in the same call. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- Every call of `h` was OWED (`Owed`, `Owes`), and came back as its assumption says: registers and memory (`Kept`; it is the same for a call and for a jump of a helper, so `.call` stands for both), the library's memory (`GoesOn`), and the record (`Fits`). `Passed` in `ComesTo` says besides that our function really made these calls. -/
def Header.Answered (H : Header) (models : Models H.assumed) (base : BitVec 64) (E : Env) (s : State) (own : Own) : History → Prop
  | [] => True
  | c :: h => H.Answered models base E s own h ∧ ∃ b x, Picks H.assumed models c.number b x ∧
      (∃ how, how ≠ .last ∧ Owed E s b.entry how (b.entry.start base s) b.room c.first) ∧ (b.contract x H.caller base own h).Owes b.room E c.first ∧ Kept b.outside H.signs .call (b.contract x H.caller base own h) E b.room c.first c.back own h ∧
      own.GoesOn h c b.outside ∧ b.says.Fits base own h c.first c.back c.dealt x

/-- `Fitting`, for several blocks at once: (address, bytes). They can come out of `from_` together, in a call that begins in `v`. -/
structure FittingAll (E : Env) (from_ : BitVec 64 → Prop) (errno : BitVec 64) (v : State) (align : Nat) (bs : List (BitVec 64 × Nat)) : Prop where
  each : ∀ b ∈ bs, b.1 ≠ 0#64 ∧ 1 ≤ b.2 ∧ b.1.toNat + b.2 ≤ 2^55 ∧ b.1.toNat % align = 0 ∧ Usable v b.1 b.2 ∧
    ∀ q, Claim.bytes b.1 b.2 q → from_ q ∧ ¬ Claim.bytes errno 4 q ∧ CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed E.writes q
  apart : bs.Pairwise fun a b => ∀ q, Claim.bytes a.1 a.2 q → ¬ Claim.bytes b.1 b.2 q

/-- The model has no answer with a new block: the function only takes blocks back. -/
def Says.NeverGives : (w : Says) → w.Model → Prop
  | .dealing d _, value => ∀ c m out gone, d.allowed c m → value c m out gone → out.fresh = []
  | _, _ => False
/-- In the call that begins in `v`, an answer of the model fits that has a new block. If the model has none at all: an answer in which a block is gone. -/
def Says.CanDeal (E : Env) (base : BitVec 64) (own : Own) (h : History) (v : State) (align : Nat) : (w : Says) → w.Model → Prop
  | .dealing d may, value => ∃ m out gone, d.Finds base own h E v m ∧ value (seen d.floats v) m out gone ∧
      FittingAll E (fun q => own.bytes h q ∨ ∃ p ∈ gone, own.Block h p q) own.errno v align (out.fresh.map fun f => (f.at_, f.bytes.length)) ∧
      (out.fresh ≠ [] ∨ gone ≠ [] ∧ Says.NeverGives (.dealing d may) value)
  | _, _ => False

/-- The judge asks for it beside the certificate, for each assumed function number `k` with `.told`. -/
def Header.ExampleTold (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCall allowed stack handed load fun base E s own a x how h v => ∃ may align,
    H.ComesTo models base E s own k a x how h v ∧ H.Answered models base E s own h ∧ a.outside = .system (.told may align) ∧ a.says.CanDeal E base own h v align x
/-- `ExampleTold` for a header in which a function lends memory: `check` asks for this form there, and refuses the other one. -/
def Header.ExampleToldLending (H : Header) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)) (load : Load := .anywhere) : Prop :=
  H.InOneCallLending allowed stack handed load id fun base E s own a x how h v => ∃ may align,
    H.ComesTo models base E s own k a x how h v ∧ H.Answered models base E s own h ∧ a.outside = .system (.told may align) ∧ a.says.CanDeal E base own h v align x
/-- `both_told` and its conclusions hold for it through this. -/
theorem Header.ExampleToldLending.plain {H : Header} {k : Nat} {models : Models H.assumed} {allowed : H.Seen → H.Held → Prop} {stack : H.Seen → H.Held → Nat} {handed : H.Seen → H.Held → List (BitVec 64 × Nat)} {load : Load}
    (ex : H.ExampleToldLending k models allowed stack handed load) : H.ExampleTold k models allowed stack handed load := Header.InOneCallLending.plain ex

/-- One call, one memory of the library, both answers; for a function that may not come back only the one with a block, for without memory it need not answer. Proved: `both_told` in JointClaimBothTold.lean. -/
def BothTold : Prop := ∀ (H : Header) (load : Load) (k : Nat) (models : Models H.assumed) (allowed : H.Seen → H.Held → Prop) (stack : H.Seen → H.Held → Nat) (handed : H.Seen → H.Held → List (BitVec 64 × Nat)),
  (∀ a ∈ H.assumed, Assumption.sound H a = true) → Each (fun a m => a.says.Fair m) H.assumed models → H.ExampleTold k models allowed stack handed load → H.slots = [] →
  ∃ (base : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (hid : Hidden H.guard) (m : H.Held),
    H.Ready allowed stack (H.handed (handed (H.seen s) m)) base plan E s own hid m load ∧
    (∀ touch, EachFrom (fun k a value => a.outside ≠ .quiet → a.Holds value H.caller base own E s (H.code base :: H.reaches base) (H.fars base own s) touch k) 0 H.assumed models) ∧
    ∃ a x how h v, H.ComesTo models base E s own k a x how h v ∧ H.Answered models base E s own h ∧
      (match a.says.mayEnd with | false => ∃ t r, Returns a.outside E v t r own h ∧ r.new = [] | true => True) ∧ ∃ t r, Returns a.outside E v t r own h ∧ (r.new ≠ [] ∨ r.gone ≠ [] ∧ a.says.NeverGives x)
end CertiFFI.Card.Entry.CallSafety.Claim.Joint
end
