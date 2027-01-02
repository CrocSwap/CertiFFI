# SPDX-License-Identifier: Apache-2.0
"""Which statements use which shared description (OpenDoor/Shared/X.lean), and where do they differ? This command gives no verdict and starts no Lean: it reads files.

    python3 -B -m tools.open_door.shared --dir DIR [ANSWER ...]

ANSWER: files with the whole output of `check --joint`, one for each function. Without them the command says only which files of DIR import which shared file. With them it says, too, whether an answer
was made with the shared file as it is now, and which answers with the same description say something different beside it: the stack (`room`), the registers that stay (`keeps`), or system calls (`outside`).
The same description means: the same name of the description, the same name of the model, and the same sums. It also says where a function of the same name is described in two ways, and whether the answers
name the same library. All this is compared as text: the same number in other words, such as 512 and 0x200, counts as different, and a name of the proof's own only as a name."""
import argparse
import pathlib
import re
import sys

from tools.open_door import check, joint, trap_ends

FIELDS = re.compile(r"(?:^|; )(entry|room|calls|jumps|inner|keeps|outside|the places in `\.dealing`) ")
SAME = ("room", "keeps", "outside", "the places in `.dealing`")          # The others say where the calls stand: they differ in each program.
LINE = re.compile(r"^SHARED DESCRIPTION of (.+?): `([^`]+)`, with the model `([^`]+)`, from (.+)$", re.M)
LIBRARY = re.compile(r"^The library: sha256 ([0-9a-f]{64}) over its [0-9]+ source files\.$", re.M)
ADDS = "  WHAT ONLY THIS STATEMENT SAYS. Another statement with the same description can say something else here: "


def used(folder):
    """{X: the files of functions that import OpenDoor/Shared/X.lean, also through another shared file}, for every X that is there or asked for."""
    base = folder / "OpenDoor"
    direct = {file: [n for m in check.imports(file.read_text(encoding="utf-8")) if (n := check.shared_name(m)) is not None] for file in sorted(base.rglob("*.lean"))}
    of = {file.stem: names for file, names in direct.items() if file.parent == base / check.SHARED}
    out = {name: [] for name in of}
    for file, todo in direct.items():
        if file.parent == base / check.SHARED:
            continue
        seen = []
        while todo:
            name, *todo = todo
            if name not in seen:
                seen.append(name)
                todo += of.get(name, [])
        for name in seen:
            out.setdefault(name, []).append(str(file.relative_to(base)))
    return out


def accepted():
    """The last lines of `check` for a proof that Lean accepts: of codes 0, 4, 6 and 7, taken from where they are made."""
    return {"VERDICT: checked", "VERDICT: conditional", *(check.Own(c).lines()[-1] for c in (False, True)),
            *(f"VERDICT: {trap_ends.last_words(never, c)}" for never in (False, True) for c in (False, True))}


def told(text):
    """What one output of `check` says: (the function, whether it was accepted, the sum of the library or None, [(described function, (names of description and model), {X: sum}, {field: text})])."""
    name = re.search(r"^THE STATEMENT, OpenDoor\.(\S+)\.result:", text, re.M)
    last = (text.strip().splitlines() or [""])[-1]
    found = []
    for line in LINE.finditer(text):
        rest = next((x[len(ADDS):].rstrip(".") for x in text[line.end():].splitlines()[:3] if x.startswith(ADDS)), "")
        cut = [*FIELDS.finditer(rest)]
        fields = {m[1]: rest[m.end():(cut[i + 1].start() if i + 1 < len(cut) else len(rest))] for i, m in enumerate(cut)}
        found.append((line[1], (line[2], line[3]), dict(re.findall(r"OpenDoor/Shared/(\w+)\.lean, sha256 ([0-9a-f]{64})", line[4])), fields))
    library = LIBRARY.search(text)
    return name[1] if name else None, last in accepted(), library and library[1], found


def spell(both):
    return f"`{both[0]}` with the model `{both[1]}`"


def report(folder, answers):
    """The lines of this command. `answers`: {place of the file: its text}."""
    files = {file.stem: file for file in sorted((folder / "OpenDoor" / check.SHARED).glob("*.lean"))}
    now = {name: joint.hashlib.sha256(file.read_bytes()).hexdigest() for name, file in files.items()}
    out, same = ["NO VERDICT: this command only reads files. What an answer of `check` says counts, not this list."], {}
    names_of, libraries = {}, {}
    for name, users in used(folder).items():
        out += [f"OpenDoor/Shared/{name}.lean, " + (f"sha256 {now[name]}" if name in now else "MISSING") + ": " + (f"imported by {', '.join(users)}" if users else "no file of a function imports it")]
    for place, text in answers.items():
        function, good, library, found = told(text)
        if function is None or not good:
            out += [f"{place}: NOT READ, for it is not the whole output of a check that was accepted"]
            continue
        if not found:
            out += [f"{function} ({place}): takes no description from a shared file as it stands"]
        if found:
            libraries.setdefault(library, []).append(f"{function} ({place})")
        for who, both, sums, fields in found:
            old = [n for n, one in sums.items() if now.get(n) != one]
            out += [f"{function} ({place}): the description of {who} is {spell(both)} from OpenDoor/Shared/{next(iter(sums))}.lean, " + (f"BUT NOT AS IT IS NOW: {', '.join(old)} changed or gone. Run `check` again" if old else "as it is now")]
            same.setdefault((both, *sums.items()), []).append((function, who, fields))
            names_of.setdefault(who, {}).setdefault(both, []).append(function)
    for who, ways in names_of.items():
        if len(ways) > 1:
            out += [f"DIFFERENT DESCRIPTIONS of {who}: " + "; ".join(f"{spell(both)} in {', '.join(names)}" for both, names in ways.items())]
    for (both, first, *_), its in same.items():
        for field in SAME:
            said = {}
            for function, who, fields in its:
                said.setdefault(fields.get(field, "(not told)"), []).append(f"{function} (of {who})")
            if len(said) > 1:
                out += [f"DIFFERENT `{field}` beside the same description, {spell(both)} from OpenDoor/Shared/{first[0]}.lean: " + "; ".join(f"{text} in {', '.join(names)}" for text, names in said.items())]
    if unknown := libraries.pop(None, []):
        out += [f"THE LIBRARY IS NOT KNOWN in {', '.join(unknown)}: the answer doesn't name it. Make sure yourself that it is the same one everywhere"]
    if len(libraries) > 1:
        out += ["DIFFERENT LIBRARIES, so the same words can mean something else: " + "; ".join(f"sha256 {one} in {', '.join(names)}" for one, names in libraries.items())]
    return out


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("answer", nargs="*", type=pathlib.Path)
    opts = parser.parse_args(argv)
    if not (opts.dir / "OpenDoor").is_dir():
        raise SystemExit(f"ERROR: {opts.dir} has no folder OpenDoor")
    print("\n".join(report(opts.dir, {str(place): place.read_text(encoding="utf-8") for place in opts.answer})))
    return 0


if __name__ == "__main__":
    sys.exit(main())
