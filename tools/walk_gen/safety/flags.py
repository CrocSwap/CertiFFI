# SPDX-License-Identifier: Apache-2.0
"""Compiler flags for the messages. The section "Compiler flags" of docs/MATRIX.md shows the same lines.

A message states as a fact only what the tool saw. For the cause it says "often" or "can": the tool sees no source.
"""
import re

GUIDE = 'See "Compiler flags" in docs/MATRIX.md'
KEEP_LOOPS = """
  gcc:   -O2 -fno-tree-loop-distribute-patterns -fno-tree-vectorize
  clang: -O2 -fno-vectorize -fno-slp-vectorize -fno-unroll-loops -mllvm -disable-loop-idiom-all
  rustc: -C opt-level=2 -C no-vectorize-loops -C no-vectorize-slp -C llvm-args=-unroll-runtime=false
         -C llvm-args=-disable-loop-idiom-all -C llvm-args=-disable-lsr
"""
ONE_COPY = "-fno-ipa-sra -fno-ipa-cp -fno-partial-inlining"


def callee(names, chosen=False):
    """What to say about a call to a function without a certify line. `names` are all its names in the ELF.
    With `chosen`, the program picks the code at its start (IFUNC)."""
    names = {n.removeprefix("__libc_") for n in names}
    for name in ("memset", "memcpy", "memmove"):
        if name in names:
            return (f"calls {name}, which has no certify line in this file. This version cannot use one for this library routine. "
                    "The call can have two kinds of cause. First, compilers often make it from a loop that fills or copies an "
                    f"array. These flags prevent that in many cases:{KEEP_LOOPS}"
                    "Not in all: with them, rustc still made the call from a loop over an array of fixed length, `[u64; 70]`. "
                    f"Second, the source can ask for it: with {name} itself, an initializer such as `= {{0}}`, many fields set to 0 "
                    "in a row, the copy of a large struct or array or, in Rust, fill, copy_from_slice or `for x in array`. These "
                    "flags do not prevent that. The tool can often read a loop of your own over an array whose length is an "
                    f"argument, compiled with these flags. The proof comes after that and can still fail. {GUIDE}")
    for name in ("strlen", "wcslen"):
        if name in names:
            return (f"calls {name}, which has no certify line in this file. This version cannot use one for this library routine. "
                    f"The call often comes from {name} in the source or from a loop that looks for the zero at the end of a text. "
                    "Such a loop is not supported either, so the compiler flags of the guide do not help. The tool can often "
                    f"read a search with a length: `while (i < n && s[i] != 0) i++;`. {GUIDE}")
    for name in ("memcmp", "bcmp"):
        if name in names:
            return (f"calls {name}, which has no certify line in this file. This version cannot use one for this library routine. "
                    "The call often comes from memcmp in the source or, in Rust, from comparing slices, arrays or texts (==, <, "
                    "starts_with). The compiler flags of the guide do not prevent that. The tool can often read a loop of your "
                    f"own with one length for both arrays. {GUIDE}")
    other = " or ".join(sorted(names))
    if chosen:
        return (f"calls {other}, which the program chooses when it starts (IFUNC, as in glibc). So this file does not say which "
                "code runs, and the call cannot be certified")
    copy = re.fullmatch(r"(\w+?)(\.(isra|constprop|part)\.\d+)+", other)
    if copy:
        return (f"calls {other}, which has no certify line in this file and cannot have one, because of its name. With such a name "
                f"it is often a copy of `{copy[1]}` that gcc made with other parameters. Adding all three of {ONE_COPY} to your "
                f"flags often prevents such copies. Then `{copy[1]}` needs a certify line before the caller. {GUIDE}")
    return (f"calls {other}, which has no certify line in this file. If you wrote this function, add one before the caller. If it "
            "comes from a library such as libc, a certify line often does not help. For the calls that are supported, see "
            '"Several functions and calls between them" in docs/MATRIX.md')


def ifunc(name):
    return (f"{name} is chosen when the program starts (IFUNC, as in glibc). So this file does not say which code runs, and "
            "neither a certify line nor a proof by hand can name it")


VECTOR = ("This is a vector or floating-point instruction, and these are not supported. Compilers often make them from a loop "
          f"over an array. They can also make them from a sum of several fields. These flags prevent that in many cases:{KEEP_LOOPS}"
          "Not in all. Other causes can be: counting the bits of a number, with a function such as __builtin_popcountll or "
          "count_ones, or in gcc also with a loop over `x &= x - 1`; in rustc a loop over an array of fixed length; the copy "
          "of a small struct; the initializer of a local array; floating-point numbers, also if they are only copied. "
          f"{GUIDE}")
UNROLLED = ("Often the compiler has unrolled a loop and added a second one for the remaining elements. These flags prevent that "
            f"in many cases:{KEEP_LOOPS}"
            "The source can also have more than one loop. That is not supported here. And gcc can turn one loop with an `if` "
            "inside into two. The flags above do not prevent that. In one test, -fno-thread-jumps in addition did. "
            f"{GUIDE}")
