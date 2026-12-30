/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
/-! Descriptions of `__fprintf_chk` and `fputc`, each with the proof that its model is `Fair`. They were read against the machine code of one library: glibc 2.39 of Ubuntu for AArch64.
A theorem that uses them is CONDITIONAL: nothing here says that a real library keeps them. Both: `outside := .system .none`, `keeps := []`; `room` is the author's number.
A CONDITION THAT NO FIELD SAYS stands in words at each of the two models, because it is about the inside of the C library. `check` prints it with every result that uses one of them. -/
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Library.C
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

/-- One argument behind the format: a number of 32 bits, or the address of a text. -/
inductive Shown | number | text  deriving DecidableEq
/-- The arguments that a format asks for. Known are ordinary characters, `%%`, `%s`, and `%d`, `%u`, `%x`, these three also with `0` and one digit for the width, as in `%02x`. `none` for everything else: `%n` writes memory, `*` takes one argument more, `%ld` and `%f` take others. -/
def shown : List (BitVec 8) → Option (List Shown)
  | [] => some []
  | 0x25#8 :: 0x25#8 :: more => shown more
  | 0x25#8 :: 0x73#8 :: more => (shown more).map (.text :: ·)
  | 0x25#8 :: 0x30#8 :: w :: c :: more => if 0x31 ≤ w.toNat ∧ w.toNat ≤ 0x39 ∧ c ∈ [0x64#8, 0x75#8, 0x78#8] then (shown more).map (.number :: ·) else none
  | 0x25#8 :: c :: more => if c ∈ [0x64#8, 0x75#8, 0x78#8] then (shown more).map (.number :: ·) else none
  | 0x25#8 :: [] => none
  | c :: more => if c = 0#8 then none else shown more
/-- They stand in x3, x4, ...: the numbers in the lower halves, the texts by their addresses. -/
def numbersFrom : Nat → List Shown → List RegBits | _, [] => [] | r, .number :: l => ⟨r, 0, 32, []⟩ :: numbersFrom (r + 1) l | r, .text :: l => numbersFrom (r + 1) l
def textsFrom : Nat → List Shown → List ArrayArg | _, [] => [] | r, .number :: l => textsFrom (r + 1) l | r, .text :: l => ⟨1, .reg r, .upTo [(0, 0)] none, .read⟩ :: textsFrom (r + 1) l

/-- `int __fprintf_chk(FILE *stream, int flag, const char *format, ...)`, to which gcc turns `fprintf` with `-D_FORTIFY_SOURCE`. FOR ONE FORMAT, which the header names; the call must have exactly this text in x2, and a text with a zero byte at its end for each `%s`.
At most five arguments behind the format, for the others stand on the stack. All texts are only read. `errno` and the library's own memory may change. -/
def fprintfChkSays (format : List (BitVec 8)) : Described :=
  let l := (shown format).getD []
  { arrays := ⟨1, .reg 2, .upTo [(0, 0)] none, .read⟩ :: textsFrom 3 l, inputs := ⟨0, 0, 64, []⟩ :: ⟨1, 0, 32, []⟩ :: numbersFrom 3 l, library := true, answer := .bits 0 0 32,
    allowed := fun _ m => m.arrays.1 = format ++ [0#8] ∧ (shown format).isSome = true ∧ l.length ≤ 5 }
/-- Any `int`. The stream is x0.
THE CONDITION THAT NO FIELD SAYS: The stream is open and belongs to this library. It calls no code of the program (`fopencookie`), no other thread uses it, and no part of the program has registered printf conversions of its own. A buffer that the program gave to the stream (`setvbuf`) counts as memory of the C library: the call may change it, and it may share no byte with anything that the statement names. The stream does not lead back into the program's own memory: what is written changes no memory of the program, neither data nor code. It would, for example, with a stream from `fmemopen` or `open_memstream`, with /proc/self/mem, or with a file, a memfd or a shared memory object that is mapped there. Nobody is reading the other end of a pipe or socket into that memory.
NOT SAID: what is printed, or that anything is. The claim tells the call with its format, numbers and texts, if it is `listed`; what `printf` makes of them is the C standard's word.
The call must come back. It does not if nobody reads the other end of a pipe any more and SIGPIPE ends the program, nor while a full pipe is not read. -/
def fprintfChkModel (format : List (BitVec 8)) : (fprintfChkSays format).Model := fun _ _ out => out.fresh = []

/-- `int fputc(int c, FILE *stream)`. It reads and writes no memory of the caller. -/
def fputcSays : Described := { library := true, inputs := [⟨0, 0, 32, []⟩, ⟨1, 0, 64, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }
/-- Any `int`. The stream is x1.
THE CONDITION THAT NO FIELD SAYS: The stream is open and belongs to this library. It calls no code of the program (`fopencookie`), no other thread uses it, and no part of the program has registered printf conversions of its own. A buffer that the program gave to the stream (`setvbuf`) counts as memory of the C library: the call may change it, and it may share no byte with anything that the statement names. The stream does not lead back into the program's own memory: what is written changes no memory of the program, neither data nor code. It would, for example, with a stream from `fmemopen` or `open_memstream`, with /proc/self/mem, or with a file, a memfd or a shared memory object that is mapped there. Nobody is reading the other end of a pipe or socket into that memory.
NOT SAID: that the character is written. The call must come back, as for `fprintfChkModel`. -/
def fputcModel : fputcSays.Model := fun _ _ out => out.fresh = []

/-! ## Both are `Fair`: for every allowed call there is an answer, and the model looks at nothing that the description does not read -/
theorem textsFrom_read : ∀ (l : List Shown) (r : Nat), ∀ a ∈ textsFrom r l, a.use = .read
  | [], _, _, h => nomatch h
  | .number :: l, r, a, h => textsFrom_read l (r + 1) a h
  | .text :: l, r, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact textsFrom_read l (r + 1) a h
/-- Arrays that are only read: the function gives nothing back for them, and so no length can change. -/
theorem read_back : ∀ (as_ : List ArrayArg), (∀ a ∈ as_, a.use = .read) → Nonempty (Results as_) ∧ ∀ (x : Rows as_) (y : Results as_), KeepsLength as_ x y
  | [], _ => ⟨⟨()⟩, fun _ _ => trivial⟩
  | ⟨n, p, l, u⟩ :: more, h => by
    obtain rfl : u = .read := h _ (List.mem_cons_self ..)
    obtain ⟨⟨z⟩, k⟩ := read_back more fun a m => h a (List.mem_cons_of_mem _ m)
    exact ⟨⟨((), z)⟩, fun x y => ⟨trivial, k x.2 y.2⟩⟩
theorem fprintfChk_fair (format : List (BitVec 8)) : Says.Fair (.described (fprintfChkSays format)) (fprintfChkModel format) := by
  obtain ⟨⟨z⟩, k⟩ := read_back (fprintfChkSays format).arrays fun a h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact textsFrom_read _ _ a h
  refine ⟨nofun, fun c m _ => ⟨⟨⟨0#32, (), ⟨(), z, (), (), (), ()⟩, []⟩, rfl⟩, fun out _ => ⟨trivial, trivial, k _ _⟩⟩, ?_⟩
  intro c c' m m' _ _ _ h _ _ _
  have h : m.arrays.1 = m'.arrays.1 := h.1
  exact ⟨rfl, congrArg (fun a => a = format ++ [0#8] ∧ (shown format).isSome = true ∧ ((shown format).getD []).length ≤ 5) h⟩
theorem fputc_fair : Says.Fair (.described fputcSays) fputcModel :=
  ⟨nofun, fun _ _ _ => ⟨⟨⟨0#32, (), ⟨(), (), (), (), (), ()⟩, []⟩, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
end CertiFFI.Card.Entry.CallSafety.Claim.Library.C
end
