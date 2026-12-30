# SPDX-License-Identifier: Apache-2.0
"""One kernel check for all instruction words that the step proofs of a listing ask about.

Every step needs two facts of its word: it goes on to the next word or to a checked target (`Continues`), and it raises
no exception of its own (`NonRaiserWord`). Checked word by word, the kernel repeats most of the work each time.
"""
import re

# RET fails the check, and Finish.atRet does not ask for it. The other rules check their word themselves.
_UNASKED = frozenset({"ret", "nop", "bti", "paciasp", "autiasp", "cbz", "condBranch"})
# The kernel keeps what it has computed until a theorem is done. For 299 words that was 6 GB, in pieces of 64 words 2 GB, but
# the pieces take half as long again. So a list of up to MOST words stays one check.
LITERAL_TEST = "(fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i)"
# These rules first ask whether Rd is SP, then for classification and encoding.
RD_FIRST = frozenset({"AddGpr", "SubGpr", "AddSp", "SubSp"})
PIECE = 64
MOST = 128
SINGLE = "(continues_of_ok (by decide +kernel)) (by decide +kernel)"


def continues(i):
    return f"(word_continues {i} (by decide))"


def both(i):
    """The two facts of word i, in the order in which the step rules take them."""
    return f"{continues(i)} (word_noRaise {i} (by decide))"


def asked(program):
    """The words of the recorded paths whose steps take the two facts."""
    return sorted({i for path in program.paths for i in path.words[:path.before_ret]
                   if program.rows[i].tag not in _UNASKED or i in program.keep_flags})


def signs(program):
    """Does a recorded path sign or check a return address, or carry the signing key for a call?"""
    return program.keep_key or any(program.rows[i].tag in ("paciasp", "autiasp") for path in program.paths for i in path.words[:path.before_ret])


def theorems(program, edge_test=None):
    words = asked(program)
    if edge_test:
        literals = ", ".join(f"{program.rows[i].word:#010x}" for i in words)
        check = combined(literals, edge_test)
    elif program.words_in_pieces and len(words) > MOST and words == list(range(len(words))):
        check = pieces(words, program.rows)
    else:
        check = None
    return lemmas(words, program.words_in_pieces, check) + (key_lemmas(program) if signs(program) else "")


def key_lemmas(program):
    """In a function that signs: no word of a recorded path (or the whole listing when keep_key is set) changes the key."""
    words = list(range(len(program.rows))) if program.keep_key else sorted({i for path in program.paths for i in path.words[:path.before_ret]})
    return f"""
abbrev keyWords : List Nat := {words}

theorem keys_ok : keyWords.all (fun i => Pac.keyCheck (listing.words i)) = true := by
  decide +kernel

theorem word_key (i : Nat) (mem : i ∈ keyWords) : Pac.KeyOk (listing.words i) :=
  Pac.keyOk_of_all keys_ok i mem
"""


def membership(words, proofs):
    """Bound the search for each word in checkedWords, even when some indices are absent."""
    if len(words) <= MOST:
        return proofs
    helpers, names = [], {}
    if words == list(range(len(words))):
        helpers.append(f"""
theorem checked (i : Nat) (h : i < {len(words)}) : i ∈ checkedWords :=
  (List.mem_range.mpr h : i ∈ List.range {len(words)})
""")
        names = dict.fromkeys(words, "checked")
    else:
        for k in range(0, len(words), PIECE):
            group = words[k:k+PIECE]
            names.update(dict.fromkeys(group, f"checked{k}"))
            helpers.append(f"""
theorem checked{k} (i : Nat) (h : i ∈ {group}) : i ∈ checkedWords :=
  List.mem_of_mem_drop (i := {k}) (List.mem_of_mem_take (i := {PIECE}) h)
""")

    helpers.append("""
theorem nextPC (img : Image) (i : Nat) : site img i + 4 = site img (i + 1) := by
  simp [Layout.pc, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
""")

    def use(m):
        i = m[2]
        return f"{m[1]} {i} ({names[int(i)]} {i} (of_decide_eq_true rfl))"

    # Timed steps take the successor PC, classification and encoding in this order; the rules in RD_FIRST have one fact
    # between the first two. Placed already proves classification. The listing encodes its own op.
    decide = " (by decide +kernel)"
    timed = re.compile(r"\bstep(\w+)Timed (\(?good\)? (?:(?!\bstep\w+Timed ).)*?)(\(word_noRaise (\d+) \(by decide\)\))\s+" +
                       re.escape("(by simp [Layout.pc, BitVec.add_assoc])") + f"((?:{re.escape(decide)})+)", re.S)

    def classified(m):
        facts = [decide] * (len(m[5]) // len(decide))
        first = int(m[1] in RD_FIRST)
        facts[first:first+2] = [f" (l.valid {m[4]} (by decide)).classified", " rfl"][:len(facts) - first]
        return f"step{m[1]}Timed {m[2]}{m[3]} (nextPC img {m[4]}){''.join(facts)}"

    def shorten(p):
        p = timed.sub(classified, p)
        p = re.sub(r"((?:code|planAt|valid) \d+) \(by decide\)", r"\1 (of_decide_eq_true rfl)", p)
        return re.sub(r"(word_continues|word_noRaise) (\d+) \(by decide\)", use, p)

    return helpers + [shorten(p) for p in proofs]


def pieces(words, rows=None):
    """The proof of `words_ok` for a long list: one theorem for each PIECE words, and the whole list from them. What `words_ok` says stays."""
    count = -(-len(words) // PIECE)
    check = """(fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i))"""
    # For a prefix, decoded already identifies all the literals. Avoid evaluating
    # the whole op array again in each kernel decision. Keep every piece statement.
    parts = ""
    if rows is not None:
        parts = f"""
theorem words_ok.map (l : List Nat) :
    l.all {check} = (l.map listing.words).all {LITERAL_TEST} := by
  simp
  rfl

theorem words_ok.list : checkedWords.map listing.words = ((List.range listing.count).map listing.words).take {len(words)} :=
  List.map_take (l := List.range listing.count) (i := {len(words)})
"""
    for k in range(count):
        proof = "  decide +kernel"
        if rows is not None:
            literals = ", ".join(f"{rows[i].word:#010x}" for i in words[k*PIECE:(k+1)*PIECE])
            parts += f"""
theorem literal{k} : ([{literals}] : List (BitVec 32)).all {LITERAL_TEST} = true := by
  decide +kernel
"""
            proof = f"""  rw [words_ok.map, List.map_take, List.map_drop, words_ok.list, decoded]
  exact literal{k}"""
        parts += f"""
theorem words_ok_{k} : ((checkedWords.drop ({PIECE} * {k})).take {PIECE}).all {check} = true := by
{proof}
"""
    cases = "".join(f"    | {k}, _ => words_ok_{k}\n" for k in range(count))
    return f"""
theorem words_of_pieces (l : List Nat) (f : Nat → Bool) (n : Nat) (short : l.length ≤ {PIECE} * n)
    (h : ∀ k, k < n → ((l.drop ({PIECE} * k)).take {PIECE}).all f = true) : l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine List.all_eq_true.1 (h (i / {PIECE}) (by omega)) _ (List.mem_iff_getElem.2 ⟨i % {PIECE}, ?_, ?_⟩)
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop, Nat.div_add_mod]
{parts}""", f"""
  words_of_pieces _ _ {count} (by decide +kernel) fun
{cases}    | k + {count}, h => absurd h (by omega)"""


def combined(literals, edge_test):
    """One kernel cache for words and edges. Equal instruction literals share a decoder computation.
    Check the list equality separately so substituting another valid instruction also fails."""
    test = LITERAL_TEST
    return f"""
abbrev words_ok.words : List (BitVec 32) := [{literals}]

theorem words_ok.all : (words_ok.words.all {test} = true) ∧
    ({edge_test}) := by
  decide +kernel

theorem words_ok.map (l : List Nat) :
    l.all (fun i => wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) =
    (l.map listing.words).all {test} := by
  simp
  rfl
""", """ by
  have h : checkedWords.map listing.words = words_ok.words := by decide +kernel
  rw [words_ok.map, h]
  exact words_ok.all.1"""


def lemmas(words, in_pieces=False, check=None):
    if not words:
        return ""
    before, proof = check or (pieces(words) if in_pieces and len(words) > MOST else ("", " by\n  decide +kernel"))
    return f"""
abbrev checkedWords : List Nat := {words}
{before}
theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i)) = true :={proof}

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem
"""


def any_address(i, proof, *, address, size, alignment, scope, pre, post):
    """Prove a store for a variable address `B`, then apply it to `address`.

    `proof` ends with `mem{i}` and uses `B`, `hB`, `span{i}` and `perm{i}`; `post` is its state after the store.
    With a negative offset the kernel would otherwise unfold both memories and count up to 2^64 minus the offset.
    """
    from textwrap import indent
    return f"""  have store{i} (B : BitVec 64) (hB : {address} = B) (span{i} : SpanAt {scope} B {size} {alignment})
      (perm{i} : WriteNormalOK E s B {size}) :
      RecordedContractN plan E {scope} 1 (site img {i}) (site img {i+1}) (atSnap s {pre}) (atSnap s ({post})) := by
{indent(proof, "  ")}
    exact mem{i}
  have mem{i} := store{i} _ rfl span{i} perm{i}"""
