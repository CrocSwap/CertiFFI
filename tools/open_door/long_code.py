"""The code in an example call, for a long function.

An example call holds the instructions of the function in its memory, and Lean checks two things of all of them: `valid` (each may be run, and its page is
mapped) and `linked` (they are those of the listing). Asked in one question, Lean looks each byte up in the whole list: 1,000 instructions take more memory
than a check may use. This writes the list in blocks, and asks one question for each block and one for the pages. The rest is proved once, for every list, in
PlatformWords.lean. The statement of the example doesn't change."""

LONG, BLOCK = 256, 64       # As PIECES_FROM and PIECE in listing.py.


def applies(count: int, *hindrances: object) -> bool:
    """Only a long function, and only if nothing stands against it: code of further functions, or signing."""
    return count > LONG and not any(hindrances)


def starts(count: int) -> range:
    return range(0, count, BLOCK)


def lists(words) -> str:
    """The instructions in blocks, and `code_words`, all of them. Before `page`."""
    out = [f"def code_{a} : List (BitVec 32) := [{', '.join(f'{x:#010x}' for x in words[a:a + BLOCK])}]" for a in starts(len(words))]
    out.append(f"def code_words : List (BitVec 32) := {' ++ '.join(f'code_{a}' for a in starts(len(words)))}")
    out.append(f"theorem code_length : code_words.length = {len(words)} := by decide +kernel")
    return "\n".join(out)


def branch(pc: int, count: int) -> str:
    """The first case of `page`."""
    return f"if {pc} ≤ i ∧ i < {pc + 4 * count} then wordByte code_words (i - {pc})"


def sites(pc: int, count: int) -> str:
    return f"Platform.Linked.sitesFrom {pc} {count}"


def checked(pc: int, count: int, stop: int) -> str:
    """`checked`, that is `valid` for all instructions. After `mapping` and `stopPC`."""
    if not (pc + 4 * count <= stop or stop < pc) or pc % 4 or pc + 4 * count > 1 << 48:
        raise ValueError(f"code of {count} instructions at {pc:#x}, end address {stop:#x}")
    first, last = pc // 4096, (pc + 4 * count - 1) // 4096
    each = "\n".join(f"theorem allowed_{a} : code_{a}.all Static.staticCheck = true := by decide +kernel" for a in starts(count))
    return f"""theorem holds : Platform.Linked.Holds page {pc} code_words :=
  Platform.Linked.holds_of_list fun i low high => by rw [code_length] at high; exact ite_eq_left ⟨low, high⟩
{each}
theorem allowed_all : code_words.all Static.staticCheck = true := by
  simp only [code_words, List.all_append, {', '.join(f'allowed_{a}' for a in starts(count))}, Bool.and_self]
theorem code_pages : mapping.pagesOK {first * 4096} {last - first + 1} = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by
  have h := Platform.Linked.valid_of_words (ret := stopPC) holds code_pages (by rw [code_length]; decide) (by rw [code_length]; decide +kernel) allowed_all
  rwa [code_length] at h"""


def linked(name: str, code: str, text: str = "listing") -> str:
    """`code_linked`, that is `linked` for all instructions. `name`: the function; `code`: how the example calls its code; `text`: and its listing."""
    return f"""theorem code_same : (List.range {text}.count).map {text}.words = code_words := Steps.{name}.decoded.trans (by decide +kernel)
theorem code_linked : Platform.Linked.linked page sites (Layout.pc {code}.pc {code}.text) {text}.words {text}.count = true := by
  have h := Platform.Linked.linked_of_words (at_ := {code}.pc) holds code_same (by decide +kernel) (by rw [code_length]; decide)
  rwa [code_length] at h"""


def aligned(name: str) -> str:
    """The proof of `aligned_all` in a joint example: the listing has proved the alignments in blocks. With an array at any address, an argument in `coded` or
    an access without alignment the question is another one, and Lean is asked as for a short function."""
    return f"""by
    first
    | exact header.aligned_everywhere (alignedBoth_of_listing (t := OpenDoor.{name}.listing) (w := OpenDoor.{name}.width) OpenDoor.{name}.aligned) l
        fun _ => sameCodes_one _ _ _ _
    | exact header.aligned_everywhere (by decide +kernel) l"""
