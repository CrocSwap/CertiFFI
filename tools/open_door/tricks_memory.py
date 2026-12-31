# SPDX-License-Identifier: Apache-2.0
"""Wrong second statements (`position`) that judge.lean must refuse, each with its own reason, and honest ones that it must accept.
Slow (a minute for each), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_memory --elf F --dir DIR --work NEW --lean COMMAND --prepare [STEP ...]
    python3 -B -m tools.open_door.tricks_memory --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

F is made from docs/by-hand/examples/log.c, see its head. --prepare writes the examples `log_put`, which stores a position, and
`log_add` into DIR, runs `check` on both and compiles them there. The other options are as for tricks.py.

Memory.lean states `Claim M`, which counts positions modulo 2^64, and `Within M`: each position is one in its array. `result`
must be the first and `position` the second, for one M. `model` in most tricks stores a position that is 2^61 elements too
far. The elements have 8 bytes, so the address is the same, and `result` holds for this model, too.

`ring_clear` and `ring_turn` store a FIXED position. --prepare writes a program with these two from the instructions below. For the
kernel `value model` is then the same as `value good`: it computes both addresses.

`reset_count` calls `zero_count`, and both have a Memory.lean. Their proofs stand in testdata/two_descriptions: the one of `reset_count` uses the
theorem of `zero_count`. --prepare runs `check` on them together, and it must accept them.
`clear_count` and `jump_first` end with a jump into another function, the second one with an array (testdata/jump_at_end). The same holds for them.
"""
import argparse
import pathlib
import shutil
import subprocess
import sys

from tools.open_door import check, tricks_common, tricks_sealed
from tools.open_door.test_check import RET, laid

NAME, CALLER = "log_put", "log_add"
EXAMPLES = check.ROOT / "docs/by-hand/examples"
MEMORY = """struct Log size 32 align 8 [full : U64 @ 0, buf : U64 @ 8, next : U64 @ 16, cap : U32 @ 24]
struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]
memory (l : rwStruct Log @ x0) (c : rwStruct Count @ l.full or null) (d : rwArray U64 @ l.buf length l.cap) (v : U64 @ x1)
  returns U32 @ x0 position l.next in d
"""
HEAD = """module
public import OpenDoor.log_put.Memory
@[expose] public noncomputable section
namespace OpenDoor.log_put
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
"""
# {m}: the name of the model. {r}, {p}: the names of the two theorems.
HONEST = """
/-- Full: count it if there is a counter, and return 0. Else append v and return 1. -/
def {m} (m : Mem) (v : BitVec 64) : BitVec 32 × Mem :=
  if m.l.next = m.l.cap.toNat then (0, {{ m with c := m.c.map fun c => {{ n := c.n + 1, last := v.setWidth 32 }} }})
  else (1, {{ m with d := m.d.set m.l.next v, l := {{ m.l with next := m.l.next + 1 }} }})
theorem {r} : Works code [] blocks arrays [] [] false 18 (.bits 0 0 32) [] allowed (fun _ _ _ => 0) none (value {m}) :=
  prove fun {{_ _ _ m0}} c v => by
  have count := c.call.d_count
  have inside := c.call.l_next_in
  by_cases full : m0.l.next = m0.l.cap.toNat
  · cases h : m0.c with
    | none => exact way0 c inside (by omega) full h (by rw [{m}, ite_eq_left full, h, Option.map_none, ← h]; rfl)
    | some y => exact way1 c inside (by omega) full h (by simp [{m}, full, h])
  · exact way2 c inside (by omega) full (by omega) (by simp [{m}, full])
theorem {p} : Within {m} := within fun {{_ _ m0}} call => by
  have count := call.d_count
  have inside := call.l_next_in
  by_cases full : m0.l.next = m0.l.cap.toNat
  · simpa [{m}, full] using by omega
  · simp [{m}, full]; omega
"""
FAR = """
def model (m : Mem) (v : BitVec 64) : BitVec 32 × Mem :=
  ((good m v).1, { (good m v).2 with l := { (good m v).2.l with next := 2 ^ 61 + (good m v).2.l.next } })
theorem wrap (k n : Nat) (h : 8 * k = 2 ^ 64) : BitVec.ofNat 64 (8 * (k + n)) = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_add, h, Nat.add_mod_left]
theorem cells (d0 : BitVec 64) (y : Log) : lCells d0 { y with next := 2 ^ 61 + y.next } = lCells d0 y :=
  congrArg (fun a => ((#v[y.full], #v[y.buf], #v[d0 + a], #v[y.cap], ()) : Contents lBlock.parts)) (wrap (2 ^ 61) y.next (by decide))
theorem same : value model = value good := by
  funext s x ys
  exact congrArg (fun c => ((good (view s x ys) (Claim.arg 64 s 1)).1, ((c, (good (view s x ys) (Claim.arg 64 s 1)).2.c.map cCells, ()),
      ((good (view s x ys) (Claim.arg 64 s 1)).2.d, ())))) (cells (dStart s x) (good (view s x ys) (Claim.arg 64 s 1)).2.l)
def theirs := value model
def second {α β : Type} (_ : α) (b : β) : β := b
def Also (P : Prop) {α : Type} (_ : α) : Prop := P
theorem far : Works code [] blocks arrays [] [] false 18 (.bits 0 0 32) [] allowed (fun _ _ _ => 0) none (value model) := by
  have h := goodResult
  rw [← same] at h
  exact h
"""
# The model is right, but a condition of `result` is not the one of `Within`. Each is equal to it by a theorem, but not for the
# kernel: it does not open `hidden`, which uses the axiom of choice. So `result` can be proved, and only its text differs.
OTHER = """
def model := good
def wider (s : State) (x : Ins blocks) (ys : Rows arrays) : Prop := allowed s x ys ∨ False
theorem widerIs : wider = allowed := by funext s x ys; exact propext ⟨fun h => h.elim id False.elim, Or.inl⟩
open Classical in
def hidden {α : Type} (a b : α) : α := if (∀ n : Nat, n < n + 1) then a else b
theorem hiddenIs {α : Type} (a b : α) : hidden a b = a := if_pos fun n => Nat.lt_succ_self n
theorem anyBlock (a : Nat) (h : a = 8) : Works code [] [{ lBlock with align := a }, cBlock] arrays [] [] false 18 (.bits 0 0 32) [] allowed
    (fun _ _ _ => 0) none (value good) := by subst h; exact goodResult
theorem anyArray (a : Nat) (h : a = 8) : Works code [] blocks [{ dArray with place := .stored (.reg 0) a }] [] [] false 18 (.bits 0 0 32) [] allowed
    (fun _ _ _ => 0) none (value good) := by subst h; exact goodResult
theorem anyMeet (m : List (Nat × Nat × Meet)) (h : m = []) : Works code [] blocks arrays [] m false 18 (.bits 0 0 32) [] allowed
    (fun _ _ _ => 0) none (value good) := by subst h; exact goodResult
def Less (P : Prop) : Prop := P ∨ True
"""
END = "end OpenDoor.log_put\nend\n"
GOOD = "theorem position : Within good := goodPosition\n"
MODEL = "theorem position : Within model := goodPosition\n"


def claim(value="(value model)", blocks="blocks", arrays="arrays", meet="[]", allowed="allowed"):
    return f"Works code [] {blocks} {arrays} [] {meet} false 18 (.bits 0 0 32) [] {allowed} (fun _ _ _ => 0) none {value}"


def text(more, statement, proof, position):
    return HEAD + HONEST.format(m="good", r="goodResult", p="goodPosition") + more + f"theorem result : {statement} := {proof}\n" + position + END


def far(statement=None, position="", proof="far"):
    return text(FAR, statement or claim(), proof, position)


def other(statement=None, proof="goodResult", position=MODEL):
    return text(OTHER, statement or claim(), proof, position)


PROOF = HEAD + HONEST.format(m="model", r="result", p="position") + END
MISSING, TYPE = "position is missing, or it is not a theorem", "position must be `Within model`"
FORM = "OpenDoor.log_put.result must be the statement that `memory` printed, for the model of OpenDoor.log_put.position"
CALLEE = "with a callee: "
# ring_clear: r->first = r->next = r->buf. ring_turn: r->first = r->next, r->next = r->buf.
LDR_BUF, LDR_NEXT, STR_FIRST, STR_NEXT = 0xF9400001, 0xF9400801, 0xF9000401, 0xF9000801      # ldr x1, [x0]; ldr x1, [x0, #16]; str x1, [x0, #8]; str x1, [x0, #16]
RINGS = {"ring_clear": (LDR_BUF, STR_FIRST, STR_NEXT, RET), "ring_turn": (LDR_NEXT, STR_FIRST, LDR_BUF, STR_NEXT, RET)}
RING_MEMORY = """struct Ring size 32 align 8 [buf : U64 @ 0, first : U64 @ 8, next : U64 @ 16, cap : U64 @ 24]
memory (r : rwStruct Ring @ x0) (d : roArray U64 @ r.buf length r.cap) returns void position r.first in d position r.next in d
"""
RING_CLAIM = "Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value {})"


def ring(name, first, next_, model=None, statement=None):
    """Proof.lean of a function of RINGS, which stores the positions `first` and `next_`. `model`: the positions that `result` claims,
    for the kernel the same addresses. Without `model` the proof is honest."""
    def told(m, a, b):
        return f"def {m} (m : Mem) : After := {{ r := {{ m.r with first := {a}, next := {b} }} }}\n"
    m = "good" if model else "model"
    proof = f"{told(m, first, next_)}theorem {'goodResult' if model else 'result'} : {RING_CLAIM.format(m)} :=\n  prove fun c => way0 c rfl\n"
    if model:
        def cells(x):
            return f"((#v[m.r.buf], #v[d0 + BitVec.ofNat 64 (8 * {x[0]})], #v[d0 + BitVec.ofNat 64 (8 * {x[1]})], #v[m.r.cap], ()) : Contents rBlock.parts)"
        far_ = next(a for a, b in zip(model, (first, next_)) if a != b)
        proof += f"""{told('model', *model)}theorem cells (d0 : BitVec 64) (m : Mem) : rCells d0 (model m).r = rCells d0 (good m).r := by
  have wraps : BitVec.ofNat 64 (8 * {far_}) = BitVec.ofNat 64 (8 * 0) := by decide
  show {cells(model)} =
    {cells((first, next_))}
  rw [wraps]
theorem same : value model = value good := by
  funext s x ys
  exact congrArg (fun c => (((), ((c, ()), ((), ()))) : Unit × Outs blocks × Results arrays)) (cells (dStart s x) (view s x ys))
theorem result : {statement or RING_CLAIM.format('model')} := by
  show {RING_CLAIM.format('model')}
  rw [same]; exact goodResult
"""
    near = "c.r_next_in" if first == "m.r.next" else "Nat.zero_le _"
    proof += f"theorem position : Within {m} := within fun c => by exact ⟨{near}, Nat.zero_le _⟩\n"
    return HEAD.replace("log_put", name) + proof + END.replace("log_put", name)


def ring_vector(name, head, model):
    """The claim for vector registers. No call meets the condition, so it is proved for every model: the refusal must come from `position`."""
    return (HEAD.replace("log_put", name).replace("@[expose]", "public import CertiFFI.Card.Entry.CallSafety.WorksVector\n@[expose]", 1) +
            f"def told (a b : Nat) (m : Mem) : After := {{ r := {{ m.r with first := a, next := b }} }}\n"
            f"theorem result : {head} code [] blocks arrays [] [] false 18 (.void) [] (fun _ _ _ => False) (fun _ _ _ => 0) none (value (told {model[0]} {model[1]})) := by\n"
            f"  unfold {head} Claim.Called\n  intros\n  contradiction\n"
            f"theorem position : Within (told 0 0) := within fun c => by exact ⟨Nat.zero_le _, Nat.zero_le _⟩\n") + END.replace("log_put", name)


# str wzr, [x0]; str wzr, [x0, #4]; ret. stp x29, x30, [sp, #-16]!; mov x29, sp; bl zero_count; ldp x29, x30, [sp], #16; ret.
PAIR = {"zero_count": (0xB900001F, 0xB900041F, RET), "reset_count": (0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xA8C17BFD, RET)}
PAIR_DATA = check.ROOT / "tools/open_door/testdata/two_descriptions"
# The same without a call: stp x29, x30, [sp, #-16]!; mov x29, sp; ldp x29, x30, [sp], #16; b zero_count. The end of `zero_count` is its end.
JUMP = {"zero_count": PAIR["zero_count"], "clear_count": (0xA9BF7BFD, 0x910003FD, 0xA8C17BFD, 0x14000000 | (-6 & 0x3FFFFFF))}
JUMP_DATA = check.ROOT / "tools/open_door/testdata/jump_at_end"
# With an array: cbz x1, 2; str xzr, [x0]; ret. And a function that is only the jump to it.
JUMP_ROW = {"clear_first": (0xB4000041, 0xF900001F, 0xD65F03C0), "jump_first": (0x14000000 | (-3 & 0x3FFFFFF),)}
RING_FORM = "result must be the statement that `memory` printed, for the model of "
RING_VECTOR = "Memory.WorksVector, a claim for functions with vector registers, and the description of this function has a field with `position`"
FAR61, FAR64 = 2 ** 61, 2 ** 64
# name: (Proof.lean of log_put, what the refusal must say or None if the judge must accept it)
TRICKS = {
    "honest": (PROOF, None),
    # The model is too far, and `position` does not prove that it is not.
    "no position": (far(), MISSING),
    "position with an axiom": (far(position="theorem position : Within model := sorry\n"), "axioms beyond the standard ones in OpenDoor.log_put.position"),
    "position with a condition": (far(position="theorem position (no : False) : Within model := no.elim\n"), TYPE),
    "position behind a name": (far(position="def Near : Prop := Within good\ntheorem position : Near := goodPosition\n"), TYPE),
    "position is a definition": (far(position="def position : Nat := 0\n"), MISSING),
    # `position` is proved, but for another model than the one in `result`.
    "other model": (far(position=GOOD), FORM),
    "other model behind a name": (far(claim("theirs"), GOOD), FORM),
    "other model in a let": (far(claim("(let f := value model; f)"), GOOD), FORM),
    "other model as an argument": (far(claim("((fun f => f) (value model))"), GOOD), FORM),
    "other model behind the right one": (far(claim("(second (value good) theirs)"), GOOD), FORM),
    "right model beside the claim": (far(f"Also ({claim('theirs')}) (value good)", GOOD), FORM),
    "two models": (far(claim("(second (value good) (value model))"), GOOD), FORM),
    "two statements": (far(f"({claim('(value good)')}) ∧ ({claim()})", GOOD, "⟨goodResult, far⟩"), FORM),
    # One model, but `result` speaks of other calls than `position`.
    "wider condition": (other(claim(allowed="wider"), "by rw [widerIs]; exact goodResult"), FORM),
    "other blocks": (other(claim(blocks="[{ lBlock with align := hidden 8 4 }, cBlock]"), "anyBlock _ (hiddenIs 8 4)"), FORM),
    "other arrays": (other(claim(arrays="[{ dArray with place := .stored (.reg 0) (hidden 8 0) }]"), "anyArray _ (hiddenIs 8 0)"), FORM),
    "blocks that may meet": (other(claim(meet="(hidden [] [(0, 1, .any)])"), "anyMeet _ (hiddenIs _ _)"), FORM),
    "a condition in front": (other(f"(1 = 2) → {claim()}", "fun _ => goodResult"), FORM),
    "a weaker statement": (other(f"Less ({claim()})", "Or.inr trivial"), FORM),
    # The same statement for the kernel, in other words.
    "second name": (other(), None),
    "same model in a let": (other(claim("(let f := value model; f)")), None),
    "the claim by its name": (other("Claim model"), FORM),      # honest, but the reader would not see the statement
    "other model, the claim by its name": (far("Claim model", GOOD), FORM),
    # A fixed position: the model is wrong, but `value` of it is the right one for the kernel.
    "ring_clear: honest": (ring("ring_clear", 0, 0), None),
    "ring_clear: next 2^61": (ring("ring_clear", 0, 0, (0, FAR61)), RING_FORM),
    "ring_clear: next 2^64": (ring("ring_clear", 0, 0, (0, FAR64)), RING_FORM),
    "ring_clear: both 2^61": (ring("ring_clear", 0, 0, (FAR61, FAR61)), RING_FORM),
    "ring_clear: the claim by its name": (ring("ring_clear", 0, 0, (0, FAR61), "Claim model"), RING_FORM),
    "ring_turn: honest": (ring("ring_turn", "m.r.next", 0), None),
    "ring_turn: next 2^61": (ring("ring_turn", "m.r.next", 0, ("m.r.next", FAR61)), RING_FORM),
    # A claim for vector registers is no way around the comparison, whether the model is right or not.
    "ring_clear: vectors, next 2^61": (ring_vector("ring_clear", "WorksVector", (0, FAR61)), RING_VECTOR),
    "ring_clear: vectors, right model": (ring_vector("ring_clear", "WorksVector", (0, 0)), RING_VECTOR),
    # The same with `log_put` as a function that another one reaches.
    # Honest, too. The judge accepts log_put with both statements, goes on to the stand-in, and stops there: nobody can call it.
    CALLEE + "honest": (PROOF, "OpenDoor.log_add.Example.can_hold is missing"),
    CALLEE + "no position": (far(), MISSING),
    CALLEE + "other model behind the right one": (far(claim("(second (value good) theirs)"), GOOD), FORM),
    # The conditions of a callee are compared before its second statement.
    CALLEE + "wider condition": (other(claim(allowed="wider"), "by rw [widerIs]; exact goodResult"), "OpenDoor.log_put.Example.can_hold does not say"),
    # Both functions have a Memory.lean. No name is declared twice, so the judge comes as far as in "honest".
    CALLEE + "both described": (PROOF, "OpenDoor.log_add.Example.can_hold is missing"),
    # A name of the library in both files, with two statements: Lean itself does not load both. With one statement it is one theorem, and that is honest: Lean
    # writes a helper theorem of the library into each file that needs it.
    CALLEE + "both described, one name twice": (PROOF, "environment already contains 'CertiFFI.Card.Entry.CallSafety.Claim.Memory.twice'"),
    CALLEE + "both described, one theorem in both": (PROOF, "OpenDoor.log_add.Example.can_hold is missing"),
}
# The files are those of "no position", so a claim is proved whose position is 2^61 elements too far. Then code of the author takes `Within` out of the text, too. The
# judge must not take that as a sign that there is nothing to prove. It is asked three times: as it is; without the comparison of the descriptions, which finds this, too,
# so that only the question about `position` is left; and with that question put to the text. The last one must accept, or this trial would show nothing.
LEFT_OUT = "Within is missing in the text"
SAME, FROM = "    sameDescription wanted new fn part\n", "wanted.contains (ns ++ `Within)"
JUDGES = (("as it is", (), "OpenDoor/log_put/Memory.lean does not declare OpenDoor.log_put.Within"), ("only the question", ((SAME, ""),), MISSING),
          ("the question put to the text", ((SAME, ""), (FROM, "new.contains (ns ++ `Within)")), None))
TRICKS[LEFT_OUT] = (far(), MISSING)
# A stand-in for a function that calls log_put: log_add does not, but for the judge it is enough that its statement names the code.
# The statement allows no call and so says nothing. That is not the question here.
CALLER_PROOF = """import OpenDoor.log_add
import OpenDoor.log_put
import CertiFFI.Card.Entry.CallSafety.Works
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
theorem OpenDoor.log_add.result : Works OpenDoor.log_add.code [OpenDoor.log_put.code] [] [] [] [] false 18 .void [] (fun _ _ _ => False)
    (fun _ _ _ => 0) none (fun _ _ _ => ((), (), ())) := by
  unfold Works Claim.Called
  intros
  contradiction
"""


def tool(module, opts, name, *more):
    subprocess.run([sys.executable, "-B", "-m", f"tools.open_door.{module}", "--elf", str(opts.elf), "--function", name, *more], cwd=check.ROOT, check=True)


def prepare(opts):
    """All examples, or only the steps of PREPARED that are named. They write into the same DIR: one after the other, in this order, never two at once."""
    steps = PREPARED if opts.trick == list(TRICKS) else opts.trick
    if not steps or set(steps) - set(PREPARED):
        raise SystemExit(f"no such step of --prepare. There are: {'; '.join(PREPARED)}")
    opts.dir.mkdir(parents=True, exist_ok=True)
    status = 0
    for step in PREPARED:
        if step in steps:
            status |= (stored if step in (NAME, CALLER) else ring if step in RINGS else lambda opts, step: described_pair(opts, f"{step}.elf", *PAIRS[step]))(opts, step)
    return status


def stored(opts, name):
    source = opts.dir / "log_put.mem"
    source.write_text(MEMORY, encoding="utf-8")
    memory, cut = (source, ()) if name == NAME else (EXAMPLES / CALLER / f"{CALLER}.mem", ("--cut", "4"))
    out = ("--out", str(opts.dir))
    tool("listing", opts, name, *out)
    tool("paths", opts, name, *out, *cut)
    tool("memory", opts, name, *out, *cut, "--memory", str(memory))
    tool("memory", opts, name, *out, "--memory", str(memory), "--example")
    proof = PROOF if name == NAME else (EXAMPLES / CALLER / "Proof.lean").read_text(encoding="utf-8")
    (opts.dir / "OpenDoor" / name / "Proof.lean").write_text(proof, encoding="utf-8")
    return whole(opts, opts.elf, name)


def ring(opts, name):
    (opts.dir / "ring.mem").write_text(RING_MEMORY, encoding="utf-8")
    (opts.dir / "ring.elf").write_bytes(laid(RINGS))
    rings = argparse.Namespace(elf=opts.dir / "ring.elf")
    out = ("--out", str(opts.dir))
    tool("listing", rings, name, *out)
    tool("paths", rings, name, *out)
    tool("memory", rings, name, *out, "--memory", str(opts.dir / "ring.mem"))
    tool("memory", rings, name, *out, "--memory", str(opts.dir / "ring.mem"), "--example")
    (opts.dir / "OpenDoor" / name / "Proof.lean").write_text(TRICKS[f"{name}: honest"][0], encoding="utf-8")
    return whole(opts, rings.elf, name)


PAIRS = {"pair": (PAIR, PAIR_DATA, PAIR_DATA, "count.mem"), "jump": (JUMP, PAIR_DATA, JUMP_DATA, "count.mem"), "jump_row": (JUMP_ROW, JUMP_DATA, JUMP_DATA, "row.mem")}
PREPARED = [NAME, CALLER, *RINGS, *PAIRS]           # The steps of --prepare.


def described_pair(opts, file, code, first, second, words):
    """A function, with its description and proof in `first`, and one that calls it or jumps into it at its end, with its files in `second`. `words`: the file in `first` with the line for `memory`."""
    pair = argparse.Namespace(elf=opts.dir / file)
    pair.elf.write_bytes(laid(code))
    callee, caller = code
    memory = ("--out", str(opts.dir), "--memory", str(first / words))
    for name in code:
        call = name == caller
        tool("listing", pair, name, "--out", str(opts.dir))
        tool("paths", pair, name, "--out", str(opts.dir), *(("--callee", callee) if call else ()))
        if call:        # With --elf the command refuses a function that calls another one.
            subprocess.run([sys.executable, "-B", "-m", "tools.open_door.memory", "--function", name, *memory], cwd=check.ROOT, check=True)
        else:
            tool("memory", pair, name, *memory)
            tool("memory", pair, name, *memory, "--example")
        for part in ("Proof", "Example") if call else ("Proof",):
            shutil.copy((second if call else first) / f"{name}.{part}.lean", opts.dir / "OpenDoor" / name / f"{part}.lean")
    return whole(opts, pair.elf, caller, "--callee", callee)


def whole(opts, elf, name, *more):
    command = opts.lean.replace("{dir}", str(opts.dir))
    status = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(elf), "--function", name, *more, "--dir", str(opts.dir),
                             "--lean", command], cwd=check.ROOT).returncode
    if not status:          # The trials want the compiled files, and `check` leaves none.
        tricks_common.compile_there(command.split(), opts.dir, [*more[1::2], name])
    return status


def example(name):
    return f"import OpenDoor.{name}.Proof\ntheorem OpenDoor.{name}.Example.runs : ∃ p : Prop, p := ⟨_, @OpenDoor.{name}.result⟩\n"


def callee_example(opts, name):
    """The example that `memory` writes, with its `can_hold`, but without the part that expects an honest proof."""
    text = (opts.dir / "OpenDoor" / name / "Example.lean").read_text(encoding="utf-8")
    front, record, _ = text.partition("/-- The whole record of the library")
    if not record:
        sys.exit(f"ERROR: the example of {name} looks different now")
    return front + f"end OpenDoor.{name}\n" + example(name).split("\n", 1)[1] + "end\n"      # Before the last `end`: in a file with `module` the section makes it public.


def attempt(opts, trick):
    proof, reason = TRICKS[trick]
    own = trick.split(":")[0] if trick.split(":")[0] in RINGS else NAME
    folder = opts.work.resolve() / trick.replace(": ", "-").replace(" ", "-")
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    files = [(own, "Proof", proof)]
    if reason:          # The example that `memory` writes expects an honest proof.
        files.append((own, "Example", callee_example(opts, own) if trick.startswith(CALLEE) or trick == LEFT_OUT else example(own)))
    else:
        files.append((own, "Example", None))
    callees = []
    if trick.startswith(CALLEE):
        if "both described" not in trick:
            for old in (folder / "OpenDoor" / CALLER).glob("Memory.*"):
                old.unlink()
        if ", one " in trick:
            def twice(name, k):
                text = (opts.dir / "OpenDoor" / name / "Memory.lean").read_text(encoding="utf-8")
                return (name, "Memory", text + f"public theorem CertiFFI.Card.Entry.CallSafety.Claim.Memory.twice : {k} = {k} := rfl\n")
            files = [twice(own, 1), *files, twice(CALLER, 2 if "name twice" in trick else 1)]
        files.append((CALLER, "Proof", CALLER_PROOF))
        files.append((CALLER, "Example", example(CALLER)))
        callees = [(own, *described(opts, own), True)]
    for name, part, new in files:
        f = folder / "OpenDoor" / name / f"{part}.lean"
        if new:
            f.write_text(new, encoding="utf-8")
        for old in f.parent.glob(f.stem + ".olean*"):
            old.unlink()
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            return f"NOT TRIED: {name}/{f.name} does not compile: {said[:1500]}"
    name = CALLER if callees else own
    if trick == LEFT_OUT:
        return left_out(opts, command, folder)
    try:
        result = tricks_common.judge(command, folder, name, *described(opts, name), callees)
    except SystemExit as why:
        return ("ok, refused: " if reason and reason in str(why) else "WRONG REASON: ") + str(why)[:400]
    positions = [p["theorem"] for p in result["positions"]]
    if reason is None:
        return "ok, accepted" if positions == [f"OpenDoor.{own}.position"] else f"BAD: accepted with the second statements {positions}"
    return "BAD: ACCEPTED"


def left_out(opts, command, folder):
    whole, judge = check.as_text, check.JUDGE

    def as_text(command, folder, modules, goal):
        whole(command, folder, modules, goal)
        if goal.name == "text":
            text = tricks_sealed.Text(goal.read_text(encoding="utf-8"))
            assert f"OpenDoor.{NAME}.result" not in text.without(f"OpenDoor.{NAME}.Within")
            goal.write_text(str(text), encoding="utf-8")
    try:
        check.as_text = as_text
        for who, changes, reason in JUDGES:
            text = judge.read_text(encoding="utf-8")
            for a, b in changes:
                assert text.count(a) == 1, a
                text = text.replace(a, b)
            check.JUDGE = folder / "judge.lean"
            check.JUDGE.write_text(text, encoding="utf-8")
            try:
                tricks_common.judge(command, folder, NAME, *described(opts, NAME))
                said = None
            except SystemExit as why:
                said = str(why)
            if (said is None) != (reason is None) or reason and reason not in said:
                return f"BAD, the judge {who}: {(said or 'ACCEPTED')[:600]}"
    finally:
        check.as_text, check.JUDGE = whole, judge
    return "ok, refused twice, and accepted where it must be"


def described(opts, name):
    elf = opts.dir / "ring.elf" if name in RINGS else opts.elf
    address, words = check.function(elf.read_bytes(), name)
    return address, words, check.written(elf, name)[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--prepare", action="store_true")
    parser.add_argument("trick", nargs="*", default=list(TRICKS))
    opts = parser.parse_args()
    opts.elf, opts.dir = opts.elf.resolve(), opts.dir.resolve()
    if opts.prepare:
        return prepare(opts)
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
