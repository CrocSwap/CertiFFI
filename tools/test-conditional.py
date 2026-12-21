#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D3026. Exercise the production registry parser and actual Lean witness command."""
from pathlib import Path
from tempfile import TemporaryDirectory
import runpy
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
api = runpy.run_path(str(ROOT / "tools/gates.py"))
prefixes = api["conditional_prefixes"]
rows = [[pid, "model-premise", const, "statement", "Doug", "reference", "accepted", "model"]
        for pid, const in [("A", "ModelA"), ("B", "ModelB")]]
claim = ["Stmt", "Machine", "demo", "A,B", "CONDITIONAL[Stmt]", "OPEN", "Good", "-", "joint"]


def reject(claim, rows):
    try:
        prefixes([claim], rows)
    except ValueError:
        return
    raise AssertionError((claim, rows))


for status in ["OPEN", "PROVED", "PROVED:Prior"]:
    assert prefixes([claim[:5] + [status] + claim[6:]], rows) == {"Stmt": ["ModelA", "ModelB"]}
assert not prefixes([claim[:4] + ["legacy"] + claim[5:]], rows)
reject(["Other"] + claim[1:], rows)
reject(claim, rows + [["Alias"] + rows[0][1:]])
reject(claim, rows + rows[:1])
for field, value in [(6, "pending"), (4, "someone"), (1, "deployment-premise"),
                     (7, "chip"), (2, "-"), (2, "ModelB")]:
    reject(claim, [rows[0][:field] + [value] + rows[0][field+1:], rows[1]])
for ids in ("-", "A,B,B", "A,B,C", "A,,B"):
    reject(claim[:3] + [ids] + claim[4:], rows)

protect = api["protect_unconditional"]
protect({}, [claim])
protect({"Stmt": claim[4]}, [claim])
for name, status in [("Stmt", "OPEN"), ("Stmt", "PROVED"), ("Old", "PROVED:Old")]:
    for leading in [" ", "\u00a0"]:
        malformed = claim[:4] + [leading + claim[4], status] + claim[6:]
        reject(malformed, rows)
        try:
            protect({name: "legacy"}, [malformed])
        except ValueError:
            continue
        raise AssertionError("malformed conditional label accepted")
    try:
        protect({name: "legacy"}, [claim[:5] + [status] + claim[6:]])
    except ValueError:
        continue
    raise AssertionError("unconditional claim was downgraded")

source = r"""
def ModelA : Prop := 1 = 1
def ModelB (_ : ModelA) : Prop := 2 = 2
def Machine (x : Nat) : Prop := (x = 4 ∧ x > 0) → x < 8 → x = 4
def Stmt : Prop := ∀ (a : ModelA) (_ : ModelB a) (x : Nat), Machine x
theorem Done : Stmt := fun _ _ _ h _ => h.1
theorem Good : ∃ x : Nat, ((x = 4 ∧ x > 0) ∧ x < 8) ∧
    (∀ (a : ModelA) (_ : ModelB a), True) :=
  ⟨4, ⟨⟨rfl, by decide⟩, by decide⟩, fun _ _ => trivial⟩

def ModelC : Prop := 3 = 3
def Extra : Prop := ∀ (a : ModelA) (_ : ModelB a) (_ : ModelC) (x : Nat), Machine x
def OtherCard (x : Nat) : Prop := x = 5 → x < 8 → x = 5
def Other : Prop := ∀ (a : ModelA) (_ : ModelB a) (x : Nat), OtherCard x
def DepEntry (a : ModelA) (x : Nat) : Prop := ModelB a → x = 1 → x = 1
def Dep : Prop := ∀ (a : ModelA) (_ : ModelB a) (x : Nat), DepEntry a x
theorem NoMachine : ∃ _x : Nat, ∀ (a : ModelA) (_ : ModelB a), True :=
  ⟨4, fun _ _ => trivial⟩
theorem Legacy : ∃ a : ModelA, ∃ _x : Nat, ModelB a :=
  ⟨rfl, 4, rfl⟩
"""
models = '"ModelA","ModelB"'
cases = [
    ("Stmt Good", "OPEN", models, True),
    ("Done Good", "PROVED", models, True),
    ("Done Good", "PROVED:Stmt", models, True),
    ("Stmt Legacy", "OPEN", "", True),
    ("Stmt Good", "OPEN", "", False),
    ("Stmt Good", "OPEN", '"ModelB","ModelA"', False),
    ("Stmt Good", "OPEN", models + ',"ModelC"', False),
    ("Extra Good", "OPEN", models, False),
    ("Dep Good", "OPEN", models, False),
    ("Other Good", "OPEN", models, False),
    ("Stmt NoMachine", "OPEN", models, False),
]
for pair, status, heads, _ in cases:
    source += f'#phasec_witness {pair} "{status}" [] [] [] [{heads}]\n'
# Time the actual command separately from importing Lean and compiling the template.
source += 'run_cmd do logInfo m!"START_NS {← IO.monoNanosNow}"\n'
source += (f'#phasec_witness Stmt Good "OPEN" [] [] [] [{models}]\n' * 50)
source += 'run_cmd do logInfo m!"STOP_NS {← IO.monoNanosNow}"\n'
sem = (ROOT / "tools/semantic.lean.in").read_text()
start = time.monotonic()
p = subprocess.run(["lean", "--stdin"], input="import Lean\n" + sem + "\n" + source,
                   text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=ROOT)
if p.returncode:
    raise SystemExit(p.stdout)
before, timed = p.stdout.split("START_NS ")
begin = int(timed.splitlines()[0])
end = int(timed.split("STOP_NS ")[1].splitlines()[0])
assert timed.count("SEM WITNESS DONE Stmt Good") == 50
assert "SEM C-claim BAD Stmt" not in timed
print(f"Conditional witness command {(end-begin)/50/1e6:.3f} ms per synthetic claim (50 runs)")
parts = before.split("SEM WITNESS DONE ")
assert len(parts) == len(cases) + 1, p.stdout
for i, (pair, status, heads, ok) in enumerate(cases):
    assert parts[i+1].startswith(pair + "\n")
    errors = [x for x in parts[i].splitlines()
              if x.startswith("SEM C-claim BAD ") and not x.startswith("SEM C-claim BAD INFO ")]
    assert ok == (not errors), (cases[i], parts[i])
    if ok and heads:
        assert "CONDITIONAL on" in parts[i]
print(f"D3026 registry and {len(cases)} Lean cases passed in {time.monotonic()-start:.3f}s")

# Only an imported CertiFFI module is unfolded by phasecClauseHead. This fixture
# distinguishes unconditional entry alone from entry AND a guarded exercise.

demo = """
def ModelA : Prop := 1 = 1
def ModelB (_ : ModelA) : Prop := 2 = 2
def Machine (x : Nat) : Prop := x = 4 → x < 8 → x = 4
def Stmt : Prop := ∀ (a : ModelA) (_ : ModelB a) (x : Nat), Machine x
theorem Done : Stmt := fun _ _ _ h _ => h
theorem Missing : ∃ x : Nat, (x = 4 ∧ x < 8) ∧ (∀ (a : ModelA) (_ : ModelB a), True) :=
  ⟨4, ⟨rfl, by decide⟩, fun _ _ => trivial⟩
theorem Full : ∃ x : Nat, (x = 4 ∧ x < 8) ∧
    (∀ (a : ModelA) (_ : ModelB a), True ∧ (∃ _ : x = 4, ∃ _ : x < 8, x = 4)) :=
  ⟨4, ⟨rfl, by decide⟩, fun _ _ => ⟨trivial, rfl, by decide, rfl⟩⟩
"""
with TemporaryDirectory() as directory:
    d = Path(directory)
    (d / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    (d / "lakefile.toml").write_text('name = "conditionaltest"\n[[lean_lib]]\nname = "CertiFFI"\n')
    (d / "CertiFFI").mkdir()
    (d / "CertiFFI/Demo.lean").write_text(demo)
    subprocess.run(["lake", "build", "CertiFFI.Demo"], cwd=d, check=True)
    check = "import Lean\nimport CertiFFI.Demo\n" + sem + "\n"
    for stmt, status in [("Stmt", "OPEN"), ("Done", "PROVED")]:
        for wit in ["Missing", "Full"]:
            check += f'#phasec_witness {stmt} {wit} "{status}" [] [] [] [{models}]\n'
    out = subprocess.run(["lake", "env", "lean", "--stdin"], input=check, text=True, cwd=d,
                         stdout=subprocess.PIPE, check=True).stdout
    assert out.count("1 guarded clauses exercised") == 4, out
    assert out.count("SEM WITNESS DONE ") == 4, out
    errors = [line for line in out.splitlines() if line.startswith("SEM C-claim BAD ")
              and not line.startswith("SEM C-claim BAD INFO ")]
    assert len(errors) == 2 and all("Missing does not state the generated type" in e
                                    for e in errors), out
    print("OPEN and PROVED both require the imported card exercise")
