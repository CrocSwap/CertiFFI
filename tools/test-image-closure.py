#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Probe the real Lean closure walker on an indirect typed reference."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import gates


def check(work):
    for exc in [ValueError("absent capture"), subprocess.SubprocessError("replay error")]:
        with patch.object(gates, "verified_generated_sources", side_effect=exc):
            if gates.c_const(work, []) != [f"C-const replay failed: {exc}"]:
                raise SystemExit("missing C-const replay diagnostic")

    def build(name, source):
        path = work / (name + ".lean")
        path.write_text(source)
        result = subprocess.run(["lean", "-j1", "-EhasSorry", path.name, "-o", name + ".olean"],
                              cwd=work, env=dict(os.environ, LEAN_PATH=str(work)), text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=55)
        if result.returncode:
            raise SystemExit(result.stdout)
        return result.stdout

    old, current = "a" * 64, "b" * 64
    source = f"/- {gates.FACTS_DATA_MARKER}\n`{old}` -/\ndef prior : Nat := 7\n"
    build("Prior", source)
    build("Via", "import Prior\ndef via : Nat := prior\n")
    build("Claims", "import Via\ntheorem hit : via = via := rfl\ntheorem clearClaim : True := True.intro\n")
    body = (ROOT / "tools/semantic.lean.in").read_text()
    result = build("Probe", "import Claims\nimport Lean\n" + body + """
run_cmd do
  let env ← getEnv
  for name in [`hit, `clearClaim] do
    let (_, _, mods) ← phasecClaimClosure {} env env.header.moduleNames name
    logInfo m!"C-imgbind MODS {name} {" ".intercalate (mods.toArray.map (·.toString)).toList}"
""")
    rows = [l for l in result.splitlines() if l.startswith("C-imgbind MODS ")]
    data = SimpleNamespace(rel="Prior.lean", name="Prior", raw=source)
    with patch.object(gates, "verified_generated_sources", return_value={data.rel}), \
         patch.object(gates, "semantic", return_value=(rows, None)):
        issues = gates.check_fact_closures(work, [data], {"hit": current, "clearClaim": current}, {current, old})
        if len(issues) != 1 or not issues[0].startswith("hit: closure reaches Prior.lean"):
            raise SystemExit((issues, result))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        check(Path(tmp))
    print("Indirect image dependency rejected, unrelated claim clear")
