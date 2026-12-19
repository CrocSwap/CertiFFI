"""Check historical replay and negative controls, with no release checkout writes."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
recipe = json.loads((here / "recipe.json").read_bytes())
parser = argparse.ArgumentParser()
parser.add_argument("--elf", required=True, type=Path)
parser.add_argument("--census", required=True, type=Path)
args = parser.parse_args()


def run(out, elf=args.elf, census=args.census, fail=False):
    result = subprocess.run([sys.executable, "-I", here / "generate.py", "--elf", elf,
                             "--census", census, "--out", out], capture_output=True)
    if (result.returncode != 0) != fail:
        raise ValueError((out, result.returncode, result.stderr))
    if not fail:
        module, = recipe["outputs"]
        files = {str(f.relative_to(out)) for f in out.rglob("*") if f.is_file()}
        if files != {module, "receipt.json"}:
            raise ValueError(files)
        data = (out / module).read_bytes()
        if json.loads((out / "receipt.json").read_bytes())["sha256"] != hashlib.sha256(data).hexdigest():
            raise ValueError("digest mismatch")
        return data


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    if run(root / "a") != run(root / "b"):
        raise ValueError("inconsistent replay")
    corrupt = root / "bad"
    corrupt.write_bytes(args.census.read_bytes() + b"!")
    run(root / "bad-table", census=corrupt, fail=True)
    run(root / "bad-image", elf=corrupt, fail=True)
    run(root / "missing", census=root / "absent", fail=True)
    run(root / "a", fail=True)
    link = root / "link"
    link.symlink_to(args.census.resolve())
    run(root / "follow", census=link, fail=True)
    run(link, fail=True)
    print("PASS two matching generations and six rejection controls")
