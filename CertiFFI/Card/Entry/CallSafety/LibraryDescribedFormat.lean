/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedPrint
/-! A description of `__vsnprintf_chk`, with the proof that its model is `Fair`. It says WHAT is written, for one format that the author names. It was read against the machine code of one library: glibc 2.39 of Ubuntu for AArch64.
A theorem that uses it is CONDITIONAL: nothing here says that a real library keeps it. `check` calls it reviewed only with the model of this file. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C.Printing
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-! ## What a format makes of its arguments -/
abbrev Text : Type := List (BitVec 8)
/-- What a format consists of: characters that stand for themselves, and one argument each for `%d`, `%u`, `%x` (these three also with `0` and one digit for the width) and `%s`. -/
inductive Piece | plain (b : BitVec 8) | signed (width : Nat) | unsigned (width : Nat) | hex (width : Nat) | text  deriving DecidableEq
def conversion (c : BitVec 8) (width : Nat) : Option Piece := if c = 0x64#8 then some (.signed width) else if c = 0x75#8 then some (.unsigned width) else if c = 0x78#8 then some (.hex width) else none
/-- `none` for everything else: `%n` writes memory, `*` takes one argument more, `%ld` and `%f` take others. The formats are those of `shown` in LibraryDescribedPrint.lean, see `shown_pieces`. -/
def pieces : Text → Option (List Piece)
  | [] => some []
  | 0x25#8 :: 0x25#8 :: more => (pieces more).map (.plain 0x25#8 :: ·)
  | 0x25#8 :: 0x73#8 :: more => (pieces more).map (.text :: ·)
  | 0x25#8 :: 0x30#8 :: w :: c :: more => if 0x31 ≤ w.toNat ∧ w.toNat ≤ 0x39 then (conversion c (w.toNat - 0x30)).bind fun p => (pieces more).map (p :: ·) else none
  | 0x25#8 :: c :: more => (conversion c 0).bind fun p => (pieces more).map (p :: ·)
  | 0x25#8 :: [] => none
  | c :: more => if c = 0#8 then none else (pieces more).map (.plain c :: ·)
def digits (base n : Nat) : Text := (Nat.toDigits base n).map fun c => BitVec.ofNat 8 c.toNat
def zeros (width : Nat) (xs : Text) : Text := List.replicate (width - xs.length) 0x30#8 ++ xs
/-- The minus sign counts for the width, and the zeros stand behind it. -/
def signedText (width : Nat) (x : BitVec 32) : Text := if x.toInt < 0 then 0x2d#8 :: zeros (width - 1) (digits 10 x.toInt.natAbs) else zeros width (digits 10 x.toNat)
/-- An argument: a number of 32 bits, or a text without the zero byte at its end. -/
inductive Value | number (x : BitVec 32) | text (t : Text)  deriving DecidableEq
/-- WHAT THE FORMAT MAKES of the arguments, first one first, without the zero byte at the end (C11 7.21.6.1, for these conversions); `none` if one is missing, left over or of the other kind. -/
def filled : List Piece → List Value → Option Text
  | [], [] => some []
  | .plain b :: l, vs => (filled l vs).map (b :: ·)
  | .text :: l, .text t :: vs => (filled l vs).map (t ++ ·)
  | .signed w :: l, .number x :: vs => (filled l vs).map (signedText w x ++ ·)
  | .unsigned w :: l, .number x :: vs => (filled l vs).map (zeros w (digits 10 x.toNat) ++ ·)
  | .hex w :: l, .number x :: vs => (filled l vs).map (zeros w (digits 16 x.toNat) ++ ·)
  | _, _ => none
/-- What stands in a buffer of `n` bytes afterwards, and the answer. `t`: the whole text. Behind the zero byte nothing is said. -/
def Printed (t : Text) (n : Nat) (answer : BitVec 32) (to : Text) : Prop :=
  answer = BitVec.ofNat 32 t.length ∧ to.length = n ∧ (n = 0 ∨ (t.take (n - 1) ++ [0#8]) <+: to)

/-! ## Where the arguments stand: behind a `va_list` -/
/-- Which arguments a format asks for: `true` a text, `false` a number of 32 bits. -/
def kinds : List Piece → List Bool | [] => [] | .plain _ :: l => kinds l | .text :: l => true :: kinds l | .signed _ :: l | .unsigned _ :: l | .hex _ :: l => false :: kinds l
/-- Each argument has a slot of 8 bytes: an address, or a number in its first 4 bytes. -/
def slots : Nat → List Bool → List Part | _, [] => [] | a, true :: l => ⟨a, 8, 1, []⟩ :: slots (a + 8) l | a, false :: l => ⟨a, 4, 1, []⟩ :: slots (a + 8) l
def slotBlock (p : Place) (l : List Bool) : Block := ⟨p, 8 * l.length, 8, slots 0 l, .read, false, false⟩
/-- The texts behind the slots at `p`, and then `rest`. -/
def slotTexts (p : Place) (rest : List ArrayArg) : Nat → List Bool → List ArrayArg
  | _, [] => rest | a, true :: l => ⟨1, .stored p a, .upTo [(0, 0)] none, .read⟩ :: slotTexts p rest (a + 8) l | a, false :: l => slotTexts p rest (a + 8) l
def slotValues (p : Place) (rest : List ArrayArg) : (a : Nat) → (l : List Bool) → Contents (slots a l) → Rows (slotTexts p rest a l) → List Value × Rows rest
  | _, [], _, m => ([], m)
  | a, true :: l, c, m => let r := slotValues p rest (a + 8) l c.2 m.2; (.text (show Text from m.1).dropLast :: r.1, r.2)
  | a, false :: l, c, m => let r := slotValues p rest (a + 8) l c.2 m; (.number (show BitVec 32 from c.1[0]) :: r.1, r.2)
/-- `struct { void *stack, *gr_top, *vr_top; int gr_offs, vr_offs; }` at x5: the `va_list` of AArch64. It is only read: glibc 2.39 works with a copy. -/
def vaList : Block := ⟨.reg 5, 32, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩, ⟨24, 4, 1, []⟩, ⟨28, 4, 1, []⟩], .read, false, false⟩
/-- The saved registers that are still to be read: the last `8 g` bytes below `gr_top`. -/
def saved (g : Nat) : Place := .before (.stored (.reg 5) 8) (8 * g)
/-- The arguments behind them. -/
def onStack : Place := .stored (.reg 5) 0
section
variable (g : Nat) (format : Text)
def vaPieces : List Piece := (pieces format).getD []
def vaBlocks : List Block := [vaList, slotBlock (saved g) ((kinds (vaPieces format)).take g), slotBlock onStack ((kinds (vaPieces format)).drop g)]
/-- The target, the format, and the texts among the arguments. -/
def vaArrays : List ArrayArg := ⟨1, .reg 0, .reg 1, .fill⟩ :: ⟨1, .reg 4, .upTo [(0, 0)] none, .read⟩ :: slotTexts (saved g) (slotTexts onStack [] 0 ((kinds (vaPieces format)).drop g)) 0 ((kinds (vaPieces format)).take g)
/-- The arguments in their order. -/
def vaValues (m : Held (vaBlocks g format) (vaArrays g format) [] false []) : List Value :=
  let first := slotValues (saved g) (slotTexts onStack [] 0 ((kinds (vaPieces format)).drop g)) 0 ((kinds (vaPieces format)).take g) m.blocks.2.1 m.arrays.2.2
  first.1 ++ (slotValues onStack [] 0 ((kinds (vaPieces format)).drop g) m.blocks.2.2.1 first.2).1
/-- `gr_offs`, as the call finds it. -/
def grOffs (m : Held (vaBlocks g format) (vaArrays g format) [] false []) : BitVec 32 := (show Contents vaList.parts from m.blocks.1).2.2.2.1[0]
end
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C.Printing

namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint Printing
section
variable (g : Nat) (format : Text)
/-- `int __vsnprintf_chk(char *to, size_t n, int flag, size_t size, const char *format, va_list list)`, to which gcc can turn `vsnprintf` with `-D_FORTIFY_SOURCE`. FOR ONE FORMAT, which the header names: the call must have exactly this text in x4.
`g`: how many registers with arguments the function that made the `va_list` has saved and nobody has read yet; `gr_offs` is then -8 `g`. In a function `f(a, b, format, ...)` these are x3 to x7, so `g` = 5. The first `g` arguments of the format stand there, the others on the stack. More than 8 are never saved; for a very large `g` the number `gr_offs` would wrap.
THE CALLER OWES `n` ≤ `size`: otherwise the library ends the program and does not come back. `size` is what the compiler knows about the target.
x0 leads to `n` bytes, which are only written, so nothing is asked of what stood there. The format, the `va_list`, the arguments and their texts are only read, and none of them shares a byte with the target. `n` and the length of the whole text are below 2^31: a longer text has no length that fits into the answer, and glibc 2.39 then answers -1. Such a call is not covered. `errno` and the library's own memory may change. -/
def vsnprintfChkSays : Described :=
  { blocks := vaBlocks g format, arrays := vaArrays g format, inputs := [⟨2, 0, 32, []⟩, ⟨3, 0, 64, []⟩], library := true, answer := .bits 0 0 32,
    allowed := fun c m => g ≤ 8 ∧ m.arrays.2.1 = format ++ [0#8] ∧ (pieces format).isSome = true ∧ grOffs g format m = BitVec.ofInt 32 (-(8 * g : Nat)) ∧ (c.x 1).toNat ≤ (c.x 3).toNat ∧ (c.x 1).toNat < 2^31 ∧
      ∀ t, filled (vaPieces format) (vaValues g format m) = some t → t.length < 2^31 }
/-- TWO CASES. It succeeds: the answer is the length of the whole text, also if it was cut, and `to` holds its first `n` - 1 bytes, or all of it if it is shorter, and a zero byte; with `n` = 0 nothing is written. Or it fails: the answer is negative, and nothing is said about the `n` bytes at `to`.
THE CONDITION THAT NO FIELD SAYS: no part of the program has registered printf conversions of its own (`register_printf_specifier`, `register_printf_modifier`, `register_printf_type`, `register_printf_function`). Then even `%d` can mean something else.
Reviewed only for an assumption with `outside := .system .none` and `keeps := []`; `room` is the author's number. -/
def vsnprintfChkModel : (vsnprintfChkSays g format).Model := fun _ m out =>
  out.fresh = [] ∧ ((∃ t, filled (vaPieces format) (vaValues g format m) = some t ∧ Printed t (show Text from m.arrays.1).length out.result out.left.arrays.1) ∨
    ((show BitVec 32 from out.result).toInt < 0 ∧ (show Text from out.left.arrays.1).length = (show Text from m.arrays.1).length))
end

/-! ## It is `Fair`: for every allowed call there is an answer, and the model looks at nothing that the description does not read -/
/-- Texts that are only read have no result. -/
def noResults (p : Place) (rest : List ArrayArg) (r : Results rest) : (a : Nat) → (l : List Bool) → Results (slotTexts p rest a l)
  | _, [] => r | a, true :: l => ((), noResults p rest r (a + 8) l) | a, false :: l => noResults p rest r (a + 8) l
theorem keeps_texts (p : Place) (rest : List ArrayArg) (r : Results rest) (kept : ∀ x : Rows rest, KeepsLength rest x r) : ∀ (a : Nat) (l : List Bool) (x : Rows (slotTexts p rest a l)), KeepsLength (slotTexts p rest a l) x (noResults p rest r a l)
  | _, [], x => kept x | a, true :: l, x => ⟨trivial, keeps_texts p rest r kept (a + 8) l x.2⟩ | a, false :: l, x => keeps_texts p rest r kept (a + 8) l x
theorem keeps_any (p : Place) (rest : List ArrayArg) (kept : ∀ (x : Rows rest) (z : Results rest), KeepsLength rest x z) : ∀ (a : Nat) (l : List Bool) (x : Rows (slotTexts p rest a l)) (z : Results (slotTexts p rest a l)), KeepsLength (slotTexts p rest a l) x z
  | _, [], x, z => kept x z | a, true :: l, x, z => ⟨trivial, keeps_any p rest kept (a + 8) l x.2 z.2⟩ | a, false :: l, x, z => keeps_any p rest kept (a + 8) l x z
theorem same_texts (p : Place) (rest : List ArrayArg) (same : ∀ x y : Rows rest, SameArrays rest x y → x = y) : ∀ (a : Nat) (l : List Bool) (x y : Rows (slotTexts p rest a l)), SameArrays (slotTexts p rest a l) x y → x = y
  | _, [], x, y, h => same x y h | a, true :: l, _, _, h => Prod.ext h.1 (same_texts p rest same (a + 8) l _ _ h.2) | a, false :: l, x, y, h => same_texts p rest same (a + 8) l x y h
theorem vsnprintfChk_fair (g : Nat) (format : Text) : Says.Fair (.described (vsnprintfChkSays g format)) (vsnprintfChkModel g format) := by
  refine ⟨fun c h => absurd h List.not_mem_nil, fun c m _ => ⟨⟨⟨(0xffffffff : BitVec 32), (), ⟨((), (), (), ()), (m.arrays.1, (), noResults _ _ (noResults _ [] () _ _) _ _), (), (), (), ()⟩, []⟩, rfl, .inr ⟨(by decide : (0xffffffff : BitVec 32).toInt < 0), rfl⟩⟩, fun out h => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · exact ⟨(fun h => Bool.noConfusion (show false = true from h)), ⟨(fun h => Bool.noConfusion (show false = true from h)), ⟨(fun h => Bool.noConfusion (show false = true from h)), trivial⟩⟩⟩
  · exact ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩
  · refine ⟨?_, ⟨trivial, keeps_any _ _ (keeps_any _ [] (fun _ _ => trivial) _ _) _ _ _ _⟩⟩
    rcases h.2 with ⟨t, _, p⟩ | ⟨_, l⟩
    · exact p.2.1
    · exact l
  · intro c c' m m' a _ bl ar _ _ _
    have x3 : c.x 3 = c'.x 3 := by simpa [argOf] using a.1 ⟨3, 0, 64, []⟩ (by simp [vsnprintfChkSays])
    have x1 : c.x 1 = c'.x 1 := a.2.2.2 1 (by simp [vsnprintfChkSays, registerRows, vaArrays])
    have len : (show Text from m.arrays.1).length = (show Text from m'.arrays.1).length := ar.1
    have fm : m.arrays.2.1 = m'.arrays.2.1 := ar.2.1
    have tx : m.arrays.2.2 = m'.arrays.2.2 := same_texts _ _ (same_texts _ [] (fun _ _ _ => rfl) _ _) _ _ _ _ ar.2.2
    have vs : vaValues g format m = vaValues g format m' := by unfold vaValues; rw [tx, show m.blocks.2.1 = m'.blocks.2.1 from bl.2.1, show m.blocks.2.2.1 = m'.blocks.2.2.1 from bl.2.2.1]
    have go : grOffs g format m = grOffs g format m' := by unfold grOffs; rw [show m.blocks.1 = m'.blocks.1 from bl.1]
    refine ⟨funext fun out => ?_, ?_⟩
    · show (_ ∧ _) = (_ ∧ _); rw [vs, len]
    · show (_ ∧ _) = (_ ∧ _); rw [vs, go, fm, x1, x3]
/-- `shown`, by which `check` reads the format, and `pieces` know the same formats, with the same arguments. -/
theorem shown_pieces : ∀ f : Text, shown f = (pieces f).map fun l => (kinds l).map fun t => if t then .text else .number := by
  intro f
  fun_induction pieces f <;> simp_all [shown, kinds, conversion, Function.comp_def]
  case case4 w c more h ih => by_cases h1 : c = 0x64#8 <;> by_cases h2 : c = 0x75#8 <;> by_cases h3 : c = 0x78#8 <;> simp_all [kinds]
  case case5 w c more h => intro a b; have := h a; omega
  case case6 c more _ _ _ ih => by_cases h1 : c = 0x64#8 <;> by_cases h2 : c = 0x75#8 <;> by_cases h3 : c = 0x78#8 <;> simp_all [kinds]
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
