# SPDX-License-Identifier: Apache-2.0
"""One kernel check for all instruction words that the step proofs of a listing ask about.

Every step needs two facts of its word: it goes on to the next word or to a checked target (`Continues`), and it raises
no exception of its own (`NonRaiserWord`). Checked word by word, the kernel repeats most of the work each time.
"""
# RET fails the check, and Finish.atRet does not ask for it. The other rules check their word themselves.
_UNASKED = frozenset({"ret", "nop", "bti", "paciasp", "autiasp", "cbz", "condBranch"})
# The kernel keeps what it has computed until a theorem is done. For 299 words that was 6 GB, in pieces of 64 words 2 GB, but
# the pieces take half as long again. So a list of up to MOST words stays one check.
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


def pieces(words):
    """The proof of `words_ok` for a long list: one theorem for each PIECE words, and the whole list from them. What `words_ok` says stays."""
    count = -(-len(words) // PIECE)
    check = """(fun i =>
    wordContinuesOk (listing.words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (listing.words i))"""
    parts = "".join(f"""
theorem words_ok_{k} : ((checkedWords.drop ({PIECE} * {k})).take {PIECE}).all {check} = true := by
  decide +kernel
""" for k in range(count))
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
    test = "(fun i => wordContinuesOk i && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord i)"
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
