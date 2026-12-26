# SPDX-License-Identifier: Apache-2.0
"""One kernel check for all instruction words that the step proofs of a listing ask about.

Every step needs two facts of its word: it goes on to the next word or to a checked target (`Continues`), and it raises
no exception of its own (`NonRaiserWord`). Checked word by word, the kernel repeats most of the work each time.
"""
# RET fails the check, and Finish.atRet does not ask for it. The other rules check their word themselves.
_UNASKED = frozenset({"ret", "nop", "cbz", "condBranch"})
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


def theorems(program):
    return lemmas(asked(program))


def lemmas(words):
    if not words:
        return ""
    return f"""
abbrev checkedWords : List Nat := {words}

theorem words_ok : checkedWords.all (fun i =>
    wordContinuesOk (listing.words i) && CardNoRetry.NonRaiserWord (listing.words i)) = true := by
  decide +kernel

theorem word_continues (i : Nat) (mem : i ∈ checkedWords) : Continues (listing.words i) :=
  continues_of_all words_ok i mem

theorem word_noRaise (i : Nat) (mem : i ∈ checkedWords) : CardNoRetry.NonRaiserWord (listing.words i) = true :=
  nonRaiser_of_all words_ok i mem
"""
