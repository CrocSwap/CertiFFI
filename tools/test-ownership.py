#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Focused D2544 controls for area ownership, rank, and Lake roots."""
from pathlib import Path
import copy
import json
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates as g


def check(ok, label):
    if not ok:
        raise SystemExit("ownership control failed: " + label)


def module(name, dep=None):
    text = "module\n" + ("public import " + dep + "\n" if dep else "") + "def f := 1\n"
    return g.Module(name.replace(".", "/") + ".lean", text)


def duplicate_packages():
    rev = "1" * 40
    direct = dict(name="IsaWitness", type="git", rev=rev)
    inherited = dict(name="IsaWitnessModel", type="path", inherited=True, dir=".lake/packages/IsaWitness/model")
    mods = [module("CertiFFI.Card.Example"), module("CertiFFI.Programs.Example.Main")]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "lakefile.toml").write_text(
            'name = "CertiFFI"\ndefaultTargets = ["CertiFFI.Card", "CertiFFI.Programs"]\n'
            '[[lean_lib]]\nname = "CertiFFI.Card"\nroots = []\nglobs = ["CertiFFI.Card.+"]\n'
            '[[lean_lib]]\nname = "CertiFFI.Programs"\nroots = []\nglobs = ["CertiFFI.Programs.+"]\n'
            f'[[require]]\nname = "IsaWitness"\ngit = "local"\nrev = "{rev}"\n')
        owner = root / ".lake/packages/IsaWitness"
        owner.mkdir(parents=True)
        (owner / "lake-manifest.json").write_text(json.dumps(dict(packages=[inherited])))

        def findings(*prefix):
            packages = [*prefix, direct, inherited]
            (root / "lake-manifest.json").write_text(json.dumps(dict(packages=packages)))
            return g.g_dep(tmp, mods)

        check(not findings(), "unique package names")
        for first in (dict(direct, rev="2" * 40), direct, dict(inherited, dir="wrong"), inherited):
            check(findings(first) == ["duplicate package name in lake-manifest.json"], str(first))


def main():
    duplicate_packages()
    area = g.LIB + ".Programs"
    example = area + ".Example"
    retired = g.LIB + ".Generic"
    leaf = example + ".Function.Client"
    mods = [module("CertiFFI.NewArea.Core"), module(leaf, "CertiFFI.NewArea.Core")]
    names = ["CertiFFI.NewArea", "CertiFFI.Programs"]
    lake = dict(name=g.LIB, defaultTargets=names,
                lean_lib=[dict(name=n, roots=[], globs=[n + ".+"]) for n in names])
    check(not g.ownership(lake, mods), "new framework area and consumer")
    check(g.framework("CertiFFI.NewArea.Core") and not g.framework(leaf), "owner")
    check(g.lane_rank(example + ".Function.Card.A") == 1, "outer rank")
    check(g.program_lane(leaf) == ("Example", "Function"), "program lane")
    check(g.ownership(lake, []), "empty tree")
    check(g.ownership(lake, mods + [mods[0]]), "duplicate module")
    for dep in [leaf, "CertiFFI", "CertiFFI.Programs", "CertiFFI.NewArea",
                example, retired + ".Bad", g.LIB + ".programs.Bad.A",
                g.LIB + ".«Programs».Example.A", "_root_.CertiFFI.NewArea.Core"]:
        check(g.ownership(lake, [module("CertiFFI.NewArea.Bad", dep), mods[1]]), dep)
    for name in [retired + ".T", g.LIB + ".generic.T", "CertiFFI.Programs", example,
                 "CertiFFI.NewArea.Generic.T", "CertiFFI.NewArea", g.LIB + ".programs.Bad"]:
        check(g.ownership(lake, mods + [module(name)]), name)
    for sep in [" ", "/- a -/", "/- a /- nested -/ b -/"]:
        for header in ["public" + sep + "import ", "public import" + sep]:
            m = g.Module("CertiFFI/NewArea/Bad.lean", "module\n" + header + leaf)
            check(m.header_ok and m.imports == [(2, leaf, True, False)], header)
            check(g.ownership(lake, [m, mods[1]]), "hidden edge " + header)
    sibling = area + ".Other.Function.Interface.X"
    check(g.ownership(lake, [mods[0], module(leaf, sibling), module(sibling)]), "sibling")
    check(not g.Module("CertiFFI/NewArea/Bad.lean",
                       "module\nprelude public import Init.Data.List.Basic").header_ok, "prelude")
    for prefix in ["private import ", "def x := 2\nimport ", "import\n", "module import "]:
        check(not g.Module("CertiFFI/NewArea/Bad.lean", prefix + leaf).header_ok, prefix)
    bad = module("CertiFFI.NewArea.Bad")
    bad.rel = "CertiFFI/NewArea.Bad.lean"
    check(g.ownership(lake, mods + [bad]), "path alias")
    for key, value in [("srcDir", "elsewhere"), ("defaultTargets", names[:1]),
                       ("defaultTargets", names + names), ("lean_lib", lake["lean_lib"][:1]),
                       ("lean_lib", lake["lean_lib"] * 2)]:
        check(g.ownership({**lake, key: value}, mods), key)
    for key, value in [("roots", names), ("globs", ["CertiFFI.+"]), ("srcDir", "hidden")]:
        x = copy.deepcopy(lake)
        x["lean_lib"][0][key] = value
        check(g.ownership(x, mods), key)
    print("D2544 ownership controls passed")


if __name__ == "__main__":
    main()
