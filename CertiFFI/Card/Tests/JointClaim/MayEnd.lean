/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaimFacts

/-! Trials for the word "or it does not come back" (`mayEnd`): where the header check takes it, and what is assumed with it and without it. -/
namespace CertiFFI.Card.Tests.JointClaim.MayEnd
open CertiFFI.Card.Entry IsaWitness.Release.Export.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-! ## Where the word may stand -/
/-- One instruction, `ret`. -/
def code : Code := ⟨0, ⟨0, 1, fun _ => 0xD65F03C0, fun _ => .ret ⟨30⟩, fun i => (Listing.Op.ret ⟨30⟩).indices i⟩, fun _ => 1⟩
def says (ends : Bool) : Described := { inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True, library := true, mayEnd := ends }
def pointers : Block := ⟨.reg 0, 32, 8, [⟨8, 8, 1, []⟩], .read, false, false⟩
def header : Header := { code := fun _ => code, blocks := [pointers], free18 := true, kept := 18, answer := .void }
def assumed (entry : Entry) (outside : Outside) (what : Says) : Assumption := { entry := entry, room := 64, calls := [0x1000], outside := outside, says := what }
def place : Entry := .at_ 0x2000
def pointer : Entry := .behind (.stored (.reg 0) 8)
def sixteen : Blocks := .gives (.reg 0) (.every 16)

/-- With system calls: taken, for a function at a known place and behind a pointer. -/
theorem right : [place, pointer].all (fun e => Assumption.sound header (assumed e (.system .none) (.described (says true)))) = true := by decide +kernel
/-- With `.quiet`: refused, for such a function would have no return at all in the sense of the claim. -/
theorem refused_quiet : [place, pointer].any (fun e => Assumption.sound header (assumed e .quiet (.described (says true)))) = false := by decide +kernel
/-- It is the word that is refused there, not the rest. -/
theorem quiet_without : [place, pointer].all (fun e => Assumption.sound header (assumed e .quiet (.described (says false)))) = true := by decide +kernel
/-- An allocator of the program's own. -/
theorem right_allocator : Assumption.sound header (assumed place (.system sixteen) (.library (.allocator sixteen false true))) = true := by decide +kernel
theorem refused_quiet_allocator : Assumption.sound header (assumed place .quiet (.library (.allocator sixteen false true))) = false := by decide +kernel
/-- A function that tells which blocks it hands out and takes back. -/
theorem right_dealing : Assumption.sound header (assumed place (.system (.told [.reg 0] 16)) (.dealing (says true) [.reg 0])) = true := by decide +kernel
theorem refused_quiet_dealing : Assumption.sound header (assumed place .quiet (.dealing (says true) [.reg 0])) = false := by decide +kernel
/-- The functions of the C library's list have no such word. -/
theorem never_the_library : [Known.strlen, .strcmp, .strchr, .memcmp, .memmove, .memcpy, .memset, .errnoLocation, .malloc, .calloc, .realloc, .free].any (fun f => (Says.library f).mayEnd) = false := by decide +kernel

/-! ## What it assumes -/
variable {o : Outside} {signs : Bool} {how : How} {c : Library.Contract} {E : Env} {room : Nat} {v : State} {own : Own} {h : History}
/-- Without the word a return is assumed. -/
theorem without (none : ∀ t r, ¬ Returns o E v t r own h) : ¬ Answers false o signs how c E room v own h := fun a => let ⟨t, r, ret⟩ := a.1; none t r ret
/-- With it none is: a function that never returns meets every contract. So a call of it promises nothing about what comes behind. -/
theorem none_needed (none : ∀ t r, ¬ Returns o E v t r own h) : Answers true o signs how c E room v own h := fun t r ret => absurd ret (none t r)
/-- With the word less is assumed than without it. -/
theorem less (a : Answers false o signs how c E room v own h) : Answers true o signs how c E room v own h := Behaves.answers a
/-- But each return that comes is as described: with one that is not, the assumption is false in both cases. -/
theorem wrong_return {t : State} {r : Dealt} (ret : Returns o E v t r own h) (bad : ¬ Kept o signs how c E room v t own h) (e : Bool) : ¬ Answers e o signs how c E room v own h := fun a => bad (a.each t r ret)
/-- An allocator with the word never answers NULL; one without it says nothing about that. -/
theorem never_null {b : Blocks} {zeros : Bool} {t : State} (g : (Known.contract own h (.allocator b zeros true)).Gives v t) : arg 64 t 0 ≠ 0 := g.1
theorem null_without {b : Blocks} {t : State} : (Known.contract own h (.allocator b false false)).Gives v t := fun no => nomatch no
/-- What the caller owes is the same with the word: the right size, asked before the call. -/
theorem owes_the_same {b : Blocks} {zeros : Bool} : (Known.contract own h (.allocator b zeros true)).Owes room E v = (Known.contract own h (.allocator b zeros false)).Owes room E v := rfl

/-! ## What the checked function still owes before the call
`P`: states that our own certified steps never leave, that are no end, and that stand at no call of the header. An endless loop in front of the call is such a set; so is each state whose next step writes where the header allows nothing, for a run through that
step has no certificate. From such a state the claim's run (`Sure`) doesn't exist, whatever the assumed functions may do instead of coming back. -/
theorem stuck {vectors : Bool} {plan : AccessPlan} {env : History → Env} {scope : History → BitVec 64 → Prop} {fars : List Far} {top : BitVec 64} {Done : History → State → Prop} {P : History → State → Prop}
    (stay : ∀ h n s t, P h s → OwnRun vectors plan (env h) (scope h) n s t → P h t) (no_end : ∀ h s, P h s → ¬ Done h s)
    (no_call : ∀ h s, P h s → ∀ (k : Nat) (f : Far) (how : How), fars[k]? = some f → s.regs._PC ∉ f.places how) {h : History} {s : State} (sure : Sure vectors plan env scope fars [] top Done h s) : ¬ P h s := by
  induction sure with
  | done d => exact fun p => no_end _ _ p d
  | own r _ ih => exact fun p => ih (stay _ _ _ _ p r)
  | land l _ _ => obtain ⟨_, no, _⟩ := l.there; cases no
  | far hit _ at_ => exact fun p => no_call _ _ p _ _ _ hit at_
  | last hit at_ => exact fun p => no_call _ _ p _ _ _ hit at_
  | farEnd hit _ _ at_ => exact fun p => no_call _ _ p _ _ _ hit at_
  | lastEnd hit _ at_ => exact fun p => no_call _ _ p _ _ _ hit at_

/-! ## Which models are taken -/
def input : Seen [] := ⟨fun _ => 0, (), []⟩
def held : Held (says true).blocks (says true).arrays (says true).vars (says true).errno (says true).coded := ⟨(), (), (), (), (), (), ()⟩
/-- A description without any answer is refused also with the word: `Fair` asks for one at every allowed call. -/
theorem refused_no_answer : ¬ Says.Fair (.described (says true)) (fun _ _ _ => False) := by
  intro fair
  obtain ⟨⟨_, no⟩, _⟩ := fair.2.1 input held trivial
  exact no
/-- TAKEN, and to be read by a person: for arguments above 100 this model allows only the answer 0. If the description is one of a function that never answers 0, the statement so assumes that it doesn't come back for them. No check can see that. -/
def zero_above : Described.Model (says true) := fun c _ out => 100 < (c.x 0).toNat → out.result = (0 : BitVec 64)
theorem taken_zero_above : Says.Fair (.described (says true)) zero_above := by
  refine ⟨nofun, fun c m _ => ⟨⟨⟨(0 : BitVec 64), (), ⟨(), (), (), (), (), ()⟩, []⟩, fun _ => rfl⟩, fun out _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  intro c c' m m' args _ _ _ _ _ _
  have same : c.x 0 = c'.x 0 := by simpa [argOf] using args.1 ⟨0, 0, 64, []⟩ (List.mem_singleton.mpr rfl)
  exact ⟨by funext out; simp only [zero_above, same], rfl⟩

#print axioms refused_quiet
#print axioms stuck
#print axioms taken_zero_above
#print axioms none_needed
end CertiFFI.Card.Tests.JointClaim.MayEnd
