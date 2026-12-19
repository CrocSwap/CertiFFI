# SPDX-License-Identifier: Apache-2.0
"""D2305 purpose and D2049 lint rules carried from the IW witgen gate."""
import os
import re
from pathlib import Path

HERE = Path(__file__).resolve().parents[2] / "Inputs" / "witness"
KINDS = {"synthesized", "recorded-EL0+contract-system", "replay"}
CLAIM_KINDS = {"recorded-EL0+contract-system", "replay"}


def claim_level(pur, claims=None, gates=None):
    """The claim-level names (boss, D2305 implementation): every theorem and witness of phasec
    tools/claims.tsv, every theorem keyed in gates.py's WITNESS_EXEMPT_IDS (witnesses retiring
    an exemption), every contract_nonvacuous name, and the explicit names in purpose.tsv
    (W4 / replay)."""
    names = {l.split("\t")[0].strip() for l in open(pur).read().split("\n")
             if l.strip() and not l.startswith("#")}
    if claims:
        rows = [l.split("\t") for l in open(claims).read().split("\n") if l.strip()]
        hdr = rows[0]
        for r in rows[1:]:
            for col in ("theorem", "witness"):
                if col in hdr and hdr.index(col) < len(r) and r[hdr.index(col)].strip():
                    names.add(r[hdr.index(col)].strip())
    if gates:
        t = open(gates).read()
        a = t.index("WITNESS_EXEMPT_IDS = {")
        b = t.index("# end WITNESS_EXEMPT_IDS", a)
        names |= set(re.findall(r'^    "([^"]+)": \(', t[a:b], re.M))
    return names


def purpose(reg, pur, claims=None, gates=None):
    claims_set = claim_level(pur, claims, gates)
    bad, gen, legacy, nclaim = [], 0, 0, 0
    for n, line in enumerate(open(reg).read().split("\n"), 1):
        if not line.strip() or line.startswith("#"):
            continue
        cols = line.split("\t")
        if len(cols) < 5 or not cols[4].strip():
            legacy += 1
            continue
        kind = cols[4].strip()
        names = {cols[0].strip(), cols[1].strip() if len(cols) > 1 else ""}
        claim = bool(names & claims_set) or any("contract_nonvacuous" in x for x in names)
        nclaim += claim
        if kind not in KINDS:
            bad.append("%d: unknown kind %r" % (n, kind))
        elif claim and kind not in CLAIM_KINDS:
            bad.append("%d: claim-level row %s has kind %s (needs recorded or replay)"
                       % (n, cols[0], kind))
        else:
            gen += 1
    for b in bad:
        print("FAIL\tpurpose\t" + b)
    print("SUMMARY\tpurpose\tclaim_names=%d\tlabelled=%d\tclaim_rows=%d\tlegacy=%d\tfailed=%d"
          % (len(claims_set), gen, nclaim, legacy, len(bad)))
    return not bad


def visible_lean(source):
    """Ignore nested comments, preserving the line containing each lambda arrow."""
    visible = list(source)
    depth = 0
    i = 0
    while i < len(source):
        if not depth and source[i] in ('"', '«'):
            # String contents and quoted identifiers can contain comment delimiters.
            close = '"' if source[i] == '"' else '»'
            end = i + 1
            while end < len(source) and source[end] != close:
                end += 2 if close == '"' and source[end] == '\\' else 1
            if end >= len(source):
                raise ValueError("unterminated quoted token in witness")
            end += 1
            if source[i:end] == '«True»':
                visible[i:end] = " True "
                i = end
                continue
        elif source.startswith("/-", i):
            depth += 1
            end = i + 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            end = i + 2
        elif not depth and source.startswith("--", i):
            end = source.find("\n", i)
            if end == -1:
                end = len(source)
        elif depth:
            end = i + 1
        else:
            i += 1
            continue
        for j in range(i, end):
            if source[j] != "\n":
                visible[j] = " "
        i = end
    if depth:
        raise ValueError("unterminated comment")
    return "".join(visible)


def true_lines(source):
    visible = visible_lean(source)
    # Only the generated frame argument has this exception.
    frame = re.compile(r"^    \(fun _ => True\) /- frame -/ hout[LPW]$", re.M)
    skip = {source.index("=>", m.start(), m.end()) for m in frame.finditer(source)}
    return {source.count("\n", 0, m.start()) + 1
            for m in re.finditer(r"=>\s*(?:\(\s*)*(?:_root_\.)?True\b", "".join(visible))
            if m.start() not in skip}


def label_proofs(path, text, paths, root):
    """Require an audited, directly importing sibling for a split label definition."""
    text = visible_lean(text)
    prefix = r"^[ \t]*(?:(?:@\[[^\]]*\]|private|noncomputable|protected|public)\s+)*"
    labels = re.findall(prefix + r"(?:abbrev|def)\s+(\w+)\s*:[^:=]*\bLab\s*:=", text, re.M)
    # A binder, qualified name or other unsupported header must not hide a Lab result.
    # Only canonical declarations above may consume these explicit result annotations.
    if len(labels) != len(re.findall(r"\bLab\b(?:\s*\))*\s*(?::=|where\b)", text)):
        return False
    if not labels:
        return True
    if root is None or not path.stem.endswith("Defs"):
        return bool(re.search(r"^(?:private )?theorem \w*_nonconst\b", text, re.M))
    proof = path.with_name(path.stem[:-4] + ".lean")
    if proof not in paths or proof.is_symlink():
        return False
    module = ".".join(path.relative_to(root).with_suffix("").parts)
    source = visible_lean(proof.read_text())
    if "public import " + module not in source.splitlines():
        return False
    # A different namespace can close and reopen around an unrelated theorem.
    # Bind both the label and the proof to their full declaration paths.
    namespaces = re.findall(r"^[ \t]*namespace\s+(\S+)", text, re.M)
    if len(namespaces) != 1 or namespaces[0] != module[:-4]:
        return False
    namespace = namespaces[0]
    scope = []
    for line in text.splitlines():
        words = line.split()
        if not words:
            continue
        if words[0] in ("section", "namespace"):
            scope.append((words[0], words[1:]))
        elif words[0] == "end":
            if not scope or scope.pop()[1] != words[1:]:
                return False
        elif re.search(r"\b(?:def|abbrev)\b", line):
            if not scope or scope[0] != ("namespace", [namespace]):
                return False
    if scope:
        return False
    if "namespace " + namespace not in source.splitlines():
        return False
    for label in labels:
        name = re.escape("_root_." + namespace + "." + label)
        # Both sides must observe this very label at the same index, if indexed.
        term = rf"({name}|\({name}\s+\d+\))"
        addr = r"(?:0x[0-9a-fA-F]+|\d+)"
        signature = (prefix + rf"theorem\s+{re.escape(label)}_nonconst\s*:\s*{term}\.pubMem\s+{addr}"
                     + rf"\s*∧\s*¬\s*\1\.pubMem\s+{addr}\s*:=")
        match = re.search(signature, source, re.M)
        if not match:
            return False
        scope = re.findall(r"^[ \t]*(?:namespace|end)\b[^\n]*", source[:match.start()], re.M)
        if scope != ["namespace " + namespace]:
            return False
    return True


def lint(paths):
    """`lint --all <repo>`: every D2049 module (reviewer-2: the rules hold repo-wide), with the
    shrink-only baseline tools/witgen/lint-baseline.tsv (path, then the offending line or the
    message as printed after `path[:line]: `, then a required reason): a baselined finding prints
    BASELINE, a baseline row that no longer matches FAILs (stale: delete it), and a row without
    a reason FAILs (reviewer-2: each row says why it is harmless or names its coverage row)."""
    base, root = None, None
    if paths[:1] == ["--all"]:
        root = Path(paths[1])
        paths = [root / name for name in (HERE / "lint-modules.txt").read_text().splitlines()]
        if not paths or len(set(paths)) != len(paths):
            raise ValueError("empty or duplicate witness lint inputs")
        base, noreason = {}, []
        for l in open(HERE / "lint-baseline.tsv", encoding="utf-8"):
            if l.strip() and not l.startswith("#"):
                c = l.rstrip("\n").split("\t")
                base[tuple(c[:2])] = False
                if len(c) < 3 or not c[2].strip():
                    noreason.append("baseline row without a reason (3rd column): %s"
                                    % "\t".join(c[:2]))
    # reviewer-2 A1b (3): a literal True inside a REGISTERED witness gets its own message, so a
    # baseline row written for an unregistered legacy witness cannot cover it once re-registered
    reg = set()
    if root is not None:
        for f in ("witnesses.tsv", "coverage.tsv"):
            for l in open(HERE / f, encoding="utf-8"):
                c = l.split("\t")
                if len(c) > 1:
                    reg.add(c[1].strip())
    dname = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                       r"(?:abbrev|def|theorem|lemma|instance|example|structure)\s+(\S+)")
    bad = []
    for p in paths:
        mod = os.path.relpath(p, root)[:-5].replace("/", ".") if root is not None else ""
        trivial = true_lines(Path(p).read_text())
        txt_scope = set(re.findall(r"^namespace (\S+)", Path(p).read_text(), re.M))
        cur = None
        for n, line in enumerate(open(p, encoding="utf-8"), 1):
            m = dname.match(line)
            if m:
                cur = m.group(1)
            if n in trivial:
                if "%s.%s" % (mod, cur) in reg or any(
                        name.endswith("." + str(cur)) and name.rpartition(".")[0] in txt_scope
                        for name in reg):
                    bad.append("%s:%d: literal True instantiation in registered witness %s: %s"
                               % (p, n, cur, line.strip()))
                else:
                    bad.append("%s:%d: literal True instantiation: %s" % (p, n, line.strip()))
            # reviewer-2 LOW-2: a label that makes nothing public (an empty `pub` list, a
            # constant-False `pubMem`) relates any two states; no frame exemption
            if re.search(r"\bpub\s*:=\s*\[\s*\]", line):
                bad.append("%s:%d: empty pub list in a label: %s" % (p, n, line.strip()))
            if re.search(r"\bpubMem\s*:=\s*fun\b[^=]*=>\s*False\b", line):
                bad.append("%s:%d: constant-False pubMem in a label: %s" % (p, n, line.strip()))
        # reviewer-2 LOW-A: a regex cannot see a label split over lines or a named constant
        # predicate, so a module that defines a label (a `Lab`-valued def) must also state that its
        # public memory is non-constant: a theorem `..._nonconst` (as PairW.pubK_nonconst)
        txt = open(p, encoding="utf-8").read()
        if not label_proofs(Path(p), txt, paths, root):
            bad.append("%s: defines a Lab but states no ..._nonconst theorem (reviewer-2 LOW-A)"
                       % p)
        # reviewer-2 C1 (fix B): C17 sees Prop binders, not a precondition moved into a subtype
        # binder; a public theorem with a `{_ // _}` binder needs `NAME_nonempty : Nonempty {…}`
        for m in re.finditer(r"^theorem (\S+)((?:(?!:=).)*?)\(\w+ : \{[^{}]*//", txt,
                             re.M | re.S):
            nm = m.group(1)
            if not re.search(r"^(?:private )?theorem %s_nonempty\s*:\s*Nonempty\s*\{"
                             % re.escape(nm), txt, re.M):
                bad.append("%s: public theorem %s has a subtype binder but no %s_nonempty : "
                           "Nonempty {…} (reviewer-2 C1)" % (p, nm, nm))
        # reviewer-2 (LOW-A residual): an anonymous label (a structure literal with `pubMem :=`
        # passed inline) is allowed only as the body of a Lab-valued def; with the rule above,
        # that def's module then states a ..._nonconst theorem
        decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                          r"(abbrev|def|theorem|lemma|instance|example|structure)\b(.*)$")
        cur = None
        for n, line in enumerate(txt.split("\n"), 1):
            m = decl.match(line)
            if m:
                cur = (m.group(1), m.group(2), n)
            if re.search(r"\bpubMem\s*:=", line):
                ok = (cur is not None and cur[0] in ("abbrev", "def")
                      and re.search(r"\bLab\s*:=", "\n".join(txt.split("\n")[cur[2] - 1:n])))
                if not ok:
                    bad.append("%s:%d: inline label literal (pubMem := outside a Lab-valued def):"
                               " %s" % (p, n, line.strip()))
    if base is not None:
        keep = []
        for b in bad:
            m = re.match(r"(.+?\.lean)(?::\d+)?: (.*)$", b)
            key = (os.path.normpath(os.path.relpath(m.group(1), root)), m.group(2).strip())
            if key in base:
                base[key] = True
                print("BASELINE\tlint\t" + b)
            else:
                keep.append(b)
        bad = keep + ["stale baseline row (no longer found; delete it): %s\t%s" % k
                      for k, hit in base.items() if not hit] + noreason
    for b in bad:
        print("FAIL\tlint\t" + b)
    print("SUMMARY\tlint\tfiles=%d\tfailed=%d" % (len(paths), len(bad)))
    return not bad
