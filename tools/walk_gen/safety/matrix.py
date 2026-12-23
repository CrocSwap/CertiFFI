# SPDX-License-Identifier: Apache-2.0
"""Check one ELF against a user-supplied value model and ABI. See docs/MATRIX.md."""
import argparse
import fcntl
import shutil
import sys
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time

from . import certification, exit_spec, typed_spec, write_spec
from .compose import Gap
from ..encodings import require

STD = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def contract(text):
    """Name the array contract of a header, or None for the scalar and prefix forms."""
    return "search" if exit_spec.matches(text) else write_spec.form(text)


def search_tactic(search, model):
    """Compare the two list functions directly, then by recursion on the elements."""
    ex = "CertiFFI.Card.Entry.CallSafety.Exit"
    step = (f"{model}, {ex}.first{'2' if len(search.arrays) == 2 else ''}, List.findIdx_cons, "
            f"{ex}.ofDiff, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, "
            "BitVec.lt_def, BitVec.le_def")
    whole = (f"{model}, List.findIdx?_eq_guard_findIdx_lt, List.idxOf, Option.guard, "
             "BitVec.add_comm, BitVec.xor_comm")
    nil = f"first | rfl | (simp [{step}]; done)"
    cons = f"""first
          | (simp_all [{step}]; done)
          | (simp_all [{step}] <;> grind)
          | (simp_all [{step}] <;> split <;> simp_all <;> grind)"""
    if len(search.arrays) == 2:
        a, b = (x.name for x in search.arrays)
        induct = f"""(induction {a} generalizing {b} with
         | nil => cases {b} with
           | nil => {nil}
           | cons _ _ => cases same
         | cons _ _ ih => cases {b} with
           | nil => cases same
           | cons _ _ =>
             have same := Nat.succ.inj same
             have ih := ih _ same
             {cons.replace(chr(10), chr(10) + "   ")})"""
    else:
        a, = (x.name for x in search.arrays)
        induct = f"""(induction {a} with
         | nil => {nil}
         | cons _ _ ih =>
          {cons})"""
    # The last alternative leaves the original equation for the author to read.
    return f"""
    by
      first
      | rfl
      | {induct}
      | (simp [{whole}]; done)
      | (simp [{whole}] <;> grind)
      | skip
"""


def author(text, ns, attempt):
    """Keep the author's text intact between imports and the pass-one tactic."""
    kind = contract(text)
    if kind == "search":
        layout, interfaces = exit_spec.interfaces(text)
    elif kind:
        layout, interfaces = write_spec.interfaces(text, kind)
    else:
        layout, interfaces = typed_spec.interfaces(text, strict=True)
    require(len(interfaces) == 1, "declare exactly one function")
    name, = interfaces
    arr = kind is not None or interfaces[name].length is not None
    rendered = f"import {ns}.Gen.Image\nopen CertiFFI {ns}\nopen scoped CertiFFI.Card.Entry.CallSafety.Certify\n"
    if kind == "fixed" and attempt == 1:
        # Match the generated module's budget for simplifying the four full expressions.
        rendered += "set_option maxHeartbeats 2000000\n"
    if kind == "search" and attempt == 1:
        # The default proof offers lemmas for every kind of exit test.
        rendered += "set_option linter.unusedSimpArgs false\n"
    rendered += text
    masked = typed_spec._headers(text).rstrip()
    require(re.search(rf"(?m)^[ \t]*layout[ \t]+{re.escape(layout)}[ \t]+from[ \t]+"
                      rf"(?:{re.escape(ns)}\.)?image[ \t]+using[ \t]+AAPCS64[ \t]*\r?$", masked),
            f"expected layout {layout} from image using AAPCS64")
    if attempt == 1:
        match = re.search(r"\bmodels\s+([A-Za-z_][A-Za-z_0-9.]*)$", masked)
        require(match, "pass 1 ends at models NAME without by")
        if kind == "search":
            return rendered + search_tactic(interfaces[name], match[1]), layout, name, arr
        rules = match[1] + ", List.foldl_append, BitVec.xor_comm, BitVec.add_comm, BitVec.mul_comm"
        if kind == "overlap":
            store = "CertiFFI.Card.Entry.CallSafety.StoreLoop"
            rules += f", {store}.forward32, {store}.update32, {store}.load32"
        if kind == "fixed":
            rules += f", {layout}.{name}.FixedLoop.model, {layout}.{name}.FixedLoop.lane"
            rules += ", CertiFFI.Card.Walk.WordResult.low_widen"
            rules += f", {layout}.{name}.FixedLoop.rotateLeft32"
        if not arr:
            rules = f"{layout}.{name}.scalarValue, " + rules
            scalar = "CertiFFI.Card.Entry.CallSafety.Scalar"
            rules += "".join(f", {scalar}.{lemma}" for lemma in
                             ("mask_low", "low_sub", "low_or", "low_const"))
            rules += ", CertiFFI.Card.Walk.WordResult.low_widen"
            rules += f", {scalar}.shiftFactor, BitVec.or_comm"
        start = "first | rfl | " if arr else ""
        # Failed grind reports a contradiction goal. Backtrack so the author
        # sees the simplified value equality instead. Lean still checks closure.
        finish = "" if arr else " <;> first | rfl | grind only | skip"
        if kind == "overlap":
            finish = " <;> congr 1 <;> funext acc pair <;> rcases pair with ⟨v | j, i⟩ <;> rfl"
        rendered += f"\n    by all_goals {start}simp [{rules}]{finish}\n"
    else:
        require(re.search(r"\bmodels\s+[A-Za-z_][A-Za-z_0-9.]*\s+by\b", masked),
                "pass 2 requires models NAME by ...")
    return rendered, layout, name, arr


def check_probes(log, names):
    found = {}
    disclosures = re.compile(
        r"^'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)[ \t]*$",
        re.MULTILINE)
    for match in disclosures.finditer(log):
        name, items = match.groups()
        require(name not in found, f"duplicate theorem: {name}")
        found[name] = sorted(x.strip() for x in items.split(",")) if items else []
    require(set(found) == set(names), f"unexpected theorem inventory: {found}")
    require(all(set(x) <= STD for x in found.values()), f"unexpected axioms: {found}")
    return found


def author_errors(log):
    """Keep the author's diagnostics and multiline goals, without Lake replay."""
    errors = []
    active = False
    for line in log.splitlines():
        # Lake prefixes the severity. Direct Lean puts it after the position.
        direct = re.match(r"(?:.*/)?[^/]+\.lean:\d+:\d+: (error|warning|info):", line)
        if direct:
            active = direct[1] == "error" and bool(re.match(r"(?:.*/)?Author\.lean:", line))
        elif line.startswith("error:"):
            active = bool(re.match(r"error: (?:.*/)?Author\.lean:\d+:\d+:", line))
        elif line.startswith(("warning:", "info:", "trace:", "Some required targets",
                              "✖ ", "⚠ ", "✔ ")):
            active = False
        if active:
            errors.append(line)
    body = "\n".join(errors).strip()
    if len(body) > 12000:
        body = body[:6000] + "\n… see Author.log for the full diagnostic …\n" + body[-6000:]
    return body


def value_goals(detail):
    """Only print remaining goals, without elaborator traces or context dumps."""
    goals = []
    active = False
    for line in detail.splitlines():
        if line.startswith("⊢ "):
            active = True
        elif not line.startswith(" "):
            active = False
        if active:
            goals.append(line)
    return "\n".join(goals)


def summary(report):
    status, stage = report["status"], report["stage"]
    if status == "pass":
        theorem = f"{report['layout']}.{report['symbol']}.certified"
        array = report["abi"] == "array"
        grant = (" The array must be readable, aligned to its element size and bounded "
                 "as declared, with exclusive end at most 2^55.") if array else ""
        example = "empty and singleton arrays" if array else "one scalar input"
        if report["abi"] in ("byte", "overlap", "fixed", "search"):
            example, grant = {
                "byte": ("empty and singleton arrays", "a writable destination and, for copy, "
                         "a disjoint readable source of equal length"),
                "overlap": ("empty, singleton and overlapping arrays", "a read/write destination "
                            "and readable source with equal word counts and live reads on overlap"),
                "fixed": ("one four-word update", "four initialized read/write words"),
                "search": ("empty input, an early exit and a full scan", "one or two readable "
                           "arrays of the declared length"),
            }[report["abi"]]
            grant = f" The entry requires {grant}, with the alignment and bounds in the input contract."
        return (f"PASS  {theorem}\n"
                "For every valid entry with the declared code loaded, a matching access plan "
                "and X30 set to a return "
                "address below 2^55, there is a run to that address with the model result, "
                "promised register preservation, step count and recorded accesses.\n"
                "Safe requires code in the allowed region, separate from the return target, "
                "ending at or below 2^55 and protected from writes including tagged aliases. "
                "CodeDet requires a unique instruction at each code address." + grant +
                f"\nConcrete witnesses checked for {example}.")
    if status == "command_failed":
        if stage == "Author":
            if report.get("value_goals"):
                label = ("Value goal for pass 2. Check the model or supply a pure proof."
                         if report["attempt"] == 1 else
                         "Unsolved author goal. Check the model and any value lemmas.")
                return label + "\n" + report["value_goals"]
            return "Author check failed. See " + report.get("author_errors", "Author.log")
        if stage in ("Gen.Paths", "Gen.Image", "Gen.Witnesses"):
            message = (f"Tool limit in {stage}. Lean rejected the checker's generated proof."
                       if report.get("generated_error") else
                       f"Build failed in {stage}. Check for a toolchain or resource failure.")
            return message + f" Report {stage}.log to the tool owner. A pass-2 proof cannot fix this."
    prefix = "Tool limit or unsupported input" if status == "gap" else "Check failed"
    return f"{prefix} at {stage}. {report.get('reason', '')}"


def record_command(out, key, args, report):
    path = out / (key + ".log")
    start = time.monotonic()
    with path.open("xb") as log:
        rc = subprocess.run(args, stdout=log, stderr=subprocess.STDOUT).returncode
    report["commands"][key] = dict(argv=args, rc=rc, sha256=digest(path),
                                    seconds=round(time.monotonic()-start, 2))
    text = path.read_text(errors="replace")
    if rc:
        if key.startswith("Gen."):
            path_re = re.escape(key.replace(".", "/") + ".lean")
            location = rf"(?:.*/)?{path_re}:\d+:\d+:"
            report["generated_error"] = bool(re.search(
                rf"^(?:error: {location}|{location} error:)", text, re.MULTILINE))
        if key == "Author" and (detail := author_errors(text)):
            note = out / "Author-errors.txt"
            note.write_text(detail + "\n", encoding="utf-8")
            report["author_errors"] = note.name
            if "unsolved goals" in detail and (goals := value_goals(detail)):
                report["value_goals"] = goals
        reason = next((line for line in text.splitlines() if line.startswith("error:")
                       or ": error" in line), key)
        raise RuntimeError(f"{key} exited {rc}: {reason}")
    return text


def run_case(elf, source_file, attempt, out, ns, gen, result):
    try:
        text = source_file.read_bytes().decode("utf-8")
        result["author_lines"] = len(text.splitlines())
        result["stage"] = "declaration"
        source, layout, name, arr = author(text, ns, attempt)
        kind = contract(text)
        result.update(symbol=name, layout=layout, abi=kind or ("array" if arr else "scalar"))

        def put(module, data):
            file = gen.joinpath(*module.split(".")).with_suffix(".lean")
            file.parent.mkdir(parents=True, exist_ok=True)
            with file.open("xb") as stream:
                stream.write(data)
            (out / (module+".lean")).write_bytes(data)
            result["sources"][module] = digest(file)

        def build(module):
            result["stage"] = module
            record_command(out, module, ["lake", "build", ns+"."+module], result)

        def probe(key, module, names):
            result["stage"] = key
            path = out / (key+".lean")
            path.write_text("import "+ns+"."+module+"\n"+"".join(
                "#print axioms "+n+"\n" for n in names))
            log = record_command(out, key, ["lake", "env", "lean", "-j1",
                                           "-EhasSorry", str(path)], result)
            result["axioms"][key] = check_probes(log, names)

        # Both the conditional proof and its concrete uses must be generatable
        # before we ask Lake for the first dependency, even on a cold checkout.
        result["stage"] = "generate"
        modules = certification.generate(elf, source, ns)
        result["stage"] = "witness generation"
        full = certification.generate(elf, source, ns, author_module=ns+".Author")
        require(all(full[k] == v for k, v in modules.items()), "nondeterministic generation")
        put("Author", source.encode())
        for key, body in full.items():
            put("Gen."+key, body.encode())
        result["stage"] = "toolchain"
        for tool in ("lake", "lean"):
            record_command(out, tool, [tool, "--version"], result)
        for module in ("Gen.Paths", "Gen.Image", "Author"):
            build(module)
        probe("certificate", "Author", [f"{layout}.{name}.certified"])
        build("Gen.Witnesses")
        kinds = {"fixed": ("fixed",), "overlap": ("empty", "one", "overlap"),
                 "search": ("empty", "early", "full")}.get(
            kind, ("empty", "one") if arr else ("scalar",))
        probe("concrete", "Gen.Witnesses",
              [f"{ns}.Concrete.{name}.{k}Case.witnessed" for k in kinds])
        result.update(stage="complete", status="pass")
    except RuntimeError as exc:
        result.update(status="command_failed", reason=str(exc))
    except (ValueError, NotImplementedError) as exc:
        status = "gap" if result["stage"] in ("generate", "witness generation") else "invalid"
        if isinstance(exc, Gap):
            result["gap"] = dict(word=exc.word, instruction=exc.tag, phase=exc.phase,
                                 paths=[dict(kind=p.kind, words=list(p.words)) for p in exc.paths])
        reason = f"{type(exc).__name__}: {exc}"
        if status == "gap":
            reason = f"Generation stopped before checking the value proof. {reason}"
        result.update(status=status, reason=reason)


def inventory(elf, author_file, out, label):
    def git(*args):
        return subprocess.check_output(["git", *args])
    tracked = git("ls-files", "-s", "-z")
    (out/(label+".index")).write_bytes(tracked)
    tools = {str(p): digest(p) for p in sorted(Path("tools/walk_gen").rglob("*"))
             if p.is_file() and "__pycache__" not in p.parts}
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        tools[name] = digest(Path(name))
    result = dict(head=git("rev-parse", "HEAD").decode().strip(),
                  index=sha256(tracked).hexdigest(), tools=tools,
                  tracked_status=git("status", "--porcelain", "--untracked-files=no").decode(),
                  elf=digest(elf), author=digest(author_file))
    write_json(out/(label+".json"), result)
    return result


def prepare_folder(folder, out):
    """Preserve a previous interrupted run while holding the checkout lock."""
    require(not folder.is_symlink() and folder.resolve() == folder.absolute(),
            "refusing a linked source directory")
    if folder.exists():
        require(folder.is_dir(), "expected a generated source directory")
        require(not subprocess.check_output(["git", "ls-files", "-z", "--", str(folder)]),
                "refusing to move tracked sources")
        allowed = {"Author.lean", "Gen/Paths.lean", "Gen/Image.lean", "Gen/Witnesses.lean"}
        for path in folder.rglob("*"):
            name = path.relative_to(folder).as_posix()
            require(not path.is_symlink() and ((name == "Gen" and path.is_dir()) or
                    (name in allowed and path.is_file())), f"unexpected source entry {name}")
        shutil.move(str(folder), str(out / "interrupted"))
    folder.mkdir()


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--author", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--pass", dest="attempt", type=int, choices=(1, 2), default=1)
    opts = parser.parse_args()
    elf, user, out = opts.elf.resolve(), opts.author.resolve(), opts.out.resolve()
    require(Path("lakefile.toml").is_file(), "run at checkout root")
    require(not out.is_relative_to(Path.cwd()), "keep evidence outside the checkout")
    out.mkdir(parents=True, exist_ok=False)
    result = dict(argv=sys.argv, python=sys.version, attempt=opts.attempt, commands={},
                  sources={}, axioms={}, stage="inventory", status="error")
    owned = False
    lock = Path("lakefile.toml").open("rb")
    try:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise RuntimeError("another matrix run is active in this checkout") from None
        before = inventory(elf, user, out, "before")
        require(before["head"] == opts.head and not before["tracked_status"], "wrong or dirty checkout")
        (out/"input.lean").write_bytes(user.read_bytes())
        key = before["author"]
        top = "Matrix"+sha256(key.encode()).hexdigest()[:20]
        folder = Path("CertiFFI/Programs")/top
        prepare_folder(folder, out)
        owned = True
        ns = "CertiFFI.Programs."+top
        result["namespace"] = ns
        run_case(elf, user, opts.attempt, out, ns, folder, result)
        for module, expected in result["sources"].items():
            path = folder.joinpath(*module.split(".")).with_suffix(".lean")
            require(digest(path) == digest(out/(module+".lean")) == expected, "generated file changed")
        require(inventory(elf, user, out, "after") == before, "source or inputs changed")
    except Exception as exc:
        result.update(status="error", reason=f"{type(exc).__name__}: {exc}")
    finally:
        if owned:
            for file in folder.rglob("*.lean"):
                if file.is_file() and file.resolve().is_relative_to(folder.resolve()):
                    file.unlink()
            for child in (folder / "Gen", folder):
                if child.is_dir() and not any(child.iterdir()):
                    child.rmdir()
        lock.close()
        write_json(out/"result.json", result)
    print(summary(result))
    return int(result["status"] != "pass")


if __name__ == "__main__":
    raise SystemExit(main())
