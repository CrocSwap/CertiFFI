# SPDX-License-Identifier: Apache-2.0
"""Check one ELF against a user-supplied value model and ABI. See docs/MATRIX.md."""
import argparse
import sys
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time

from . import certification, typed_spec
from .compose import Gap
from ..encodings import require

STD = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def author(text, ns, attempt):
    """Keep the author's text intact between imports and the pass-one tactic."""
    layout, interfaces = typed_spec.interfaces(text)
    require(len(interfaces) == 1, "declare exactly one function")
    name, = interfaces
    arr = interfaces[name].length is not None
    rendered = f"import {ns}.Gen.Image\nopen CertiFFI {ns}\nopen scoped CertiFFI.Card.Entry.CallSafety.Certify\n" + text
    masked = typed_spec._headers(text).rstrip()
    if attempt == 1:
        match = re.search(r"\bmodels\s+([A-Za-z_][A-Za-z_0-9.]*)$", masked)
        require(match, "pass 1 ends at models NAME without by")
        rules = match[1] + ", List.foldl_append, BitVec.xor_comm, BitVec.add_comm, BitVec.mul_comm"
        if not arr:
            rules = f"{layout}.{name}.scalarValue, " + rules
            scalar = "CertiFFI.Card.Entry.CallSafety.Scalar"
            rules += "".join(f", {scalar}.{lemma}" for lemma in
                             ("mask_low", "low_sub", "low_or", "low_const"))
            rules += ", CertiFFI.Card.Walk.WordResult.low_widen"
            rules += f", {scalar}.shiftFactor, BitVec.or_comm"
        start = "first | rfl | " if arr else ""
        finish = "" if arr else " <;> grind only"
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


def record_command(out, key, args, report):
    path = out / (key + ".log")
    start = time.monotonic()
    with path.open("xb") as log:
        rc = subprocess.run(args, stdout=log, stderr=subprocess.STDOUT).returncode
    report["commands"][key] = dict(argv=args, rc=rc, sha256=digest(path),
                                    seconds=round(time.monotonic()-start, 2))
    text = path.read_text(errors="replace")
    if rc:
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
        result.update(symbol=name, layout=layout, abi="array" if arr else "scalar")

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

        put("Author", source.encode())
        result["stage"] = "generate"
        modules = certification.generate(elf, source, ns)
        for key, body in modules.items():
            put("Gen."+key, body.encode())
        for module in ("Gen.Paths", "Gen.Image", "Author"):
            build(module)
        probe("certificate", "Author", [f"{layout}.{name}.certified"])
        result["stage"] = "witness generation"
        full = certification.generate(elf, source, ns, author_module=ns+".Author")
        require(all(full[k] == v for k, v in modules.items()), "nondeterministic generation")
        put("Gen.Witnesses", full["Witnesses"].encode())
        build("Gen.Witnesses")
        kinds = ("empty", "one") if arr else ("scalar",)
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
        if result["stage"] == "generate":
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
    try:
        before = inventory(elf, user, out, "before")
        require(before["head"] == opts.head and not before["tracked_status"], "wrong or dirty checkout")
        (out/"input.lean").write_bytes(user.read_bytes())
        for tool in ("lake", "lean"):
            record_command(out, tool, [tool, "--version"], result)
        key = before["author"]
        top = "Matrix"+sha256(key.encode()).hexdigest()[:20]
        folder = Path("CertiFFI/Programs")/top
        folder.mkdir(exist_ok=False)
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
        write_json(out/"result.json", result)
    print(result["status"], result["stage"], result.get("reason", ""))
    return int(result["status"] != "pass")


if __name__ == "__main__":
    raise SystemExit(main())
