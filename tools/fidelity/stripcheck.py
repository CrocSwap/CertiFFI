#!/usr/bin/env python3
"""Check that a scratch COMPUTABLE model copy is the canonical model under the keyword strip only.

Usage: stripcheck.py CANONICAL_MODEL_DIR SCRATCH_COPY_DIR [ROOT ...]
Roots default to ArmFull and Sail.AbstractRealRat (the T0 replay's model imports).

(a) Compute the source import closure of the roots inside CANONICAL_MODEL_DIR. Symlinks are
    resolved, so Sail -> ../vendor/sail-runtime/Sail is followed. Modules not found under the dir
    (Init, Std, Lean) are toolchain modules and are listed, not hashed.
(b) Apply only the transform used for the copy (perf_postpass L1 undone):
      ArmFull/Fn/*.lean : every line-initial "noncomputable def " becomes "def ";
      ArmFull.lean      : the line-initial "noncomputable def initialState " becomes
                          "def initialState ".
    Every other file is unchanged.
(c) Require byte equality of every transformed closure file with the same path in the copy.
Prints the closure hash of the canonical sources and of the copy:
sha256 over sorted "path\\0sha256(content)\\n" lines.
Exit 0 iff (c) holds for every file.
"""
import hashlib
import os
import re
import sys

KW = {"module", "prelude", "public", "meta", "import", "all"}


def header_imports(text):
    """Imports in the module header: tokens up to the first non-header token."""
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    out, expect = [], False
    for tok in text.split():
        if expect:
            if tok == "all":
                continue
            out.append(tok)
            expect = False
        elif tok == "import":
            expect = True
        elif tok not in KW:
            break
    return out


def path_of(root, mod):
    p = os.path.join(root, *mod.split(".")) + ".lean"
    return p if os.path.exists(p) else None


def closure(root, roots):
    seen, ext, todo = {}, set(), list(roots)
    while todo:
        m = todo.pop()
        if m in seen or m in ext:
            continue
        p = path_of(root, m)
        if p is None:
            ext.add(m)
            continue
        with open(os.path.realpath(p), "rb") as f:
            data = f.read()
        seen[m] = data
        todo.extend(header_imports(data.decode("utf-8")))
    return seen, ext


def transform(mod, data):
    if mod.startswith("ArmFull.Fn."):
        return re.sub(rb"(?m)^noncomputable def ", b"def ", data)
    if mod == "ArmFull":
        return re.sub(rb"(?m)^noncomputable def initialState ", b"def initialState ", data)
    return data


def chash(files):
    h = hashlib.sha256()
    for m in sorted(files):
        h.update(m.encode() + b"\0" + hashlib.sha256(files[m]).hexdigest().encode() + b"\n")
    return h.hexdigest()


def main():
    canon, copy = sys.argv[1], sys.argv[2]
    roots = sys.argv[3:] or ["ArmFull", "Sail.AbstractRealRat"]
    src, ext = closure(canon, roots)
    want = {m: transform(m, d) for m, d in src.items()}
    got, bad = {}, []
    for m in sorted(want):
        p = path_of(copy, m)
        if p is None:
            bad.append("missing in copy: " + m)
            continue
        with open(os.path.realpath(p), "rb") as f:
            got[m] = f.read()
        if got[m] != want[m]:
            bad.append("differs: " + m)
    changed = sum(1 for m in src if want[m] != src[m])
    print("roots:", " ".join(roots))
    print("closure modules: %d (transformed: %d); toolchain modules: %s"
          % (len(src), changed, " ".join(sorted(ext))))
    print("canonical closure sha256:", chash(src))
    print("copy closure sha256:     ", chash(got))
    print("canonical-after-strip sha256:", chash(want))
    for b in bad[:20]:
        print("FAIL", b)
    print("RESULT:", "PASS" if not bad else "FAIL (%d files)" % len(bad))
    sys.exit(0 if not bad else 1)


if __name__ == "__main__":
    main()
