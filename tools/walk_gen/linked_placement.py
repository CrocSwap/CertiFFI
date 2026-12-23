# SPDX-License-Identifier: Apache-2.0
"""Instantiate the image lookup, access plan and direct calls at linked PCs."""
from .cli import camel_name
from .program import program


def generate(kernel, stage, inventory):
    reg = program()
    out = stage.joinpath(*reg.gen.split("."), "Placed")
    out.mkdir(parents=True, exist_ok=True)
    for symbol, rows in kernel.rows.items():
        index = inventory.index(symbol)
        name = camel_name(symbol)
        key = name[0].lower() + name[1:]
        calls = [(i, camel_name(kernel.edges[symbol, i]))
                 for i, row in enumerate(rows) if row.tag == "bl"]
        children = sorted({child for _, child in calls})
        ns = reg.card + ".Symbols"
        lines = [
            "/- SPDX-License-Identifier: Apache-2.0 -/",
            "module",
            f"public import {reg.card}.LinkedPlan",
            f"public import {reg.gen}.Symbols.{name}",
            f"public import {reg.gen}.{name}Blocks",
            *(f"public import {reg.gen}.{child}" for child in children),
            "",
            "@[expose] public noncomputable section",
            f"namespace {ns}",
            f"open {reg.gen}.{name} {reg.gen}.{name}Blocks",
            "open CertiFFI.Card.Walk",
            "set_option autoImplicit false",
            "set_option maxRecDepth 40000",
            "set_option maxHeartbeats 4000000",
            "",
            f"theorem {key}Code (a : {reg.image_args}) :",
            "    CodeAt (imageEnv KernelImage.layout a KernelImage.image) (Shared.base listing) := by",
        ]
        if calls:
            lines += [
                f"  have allWords := {key}.code (a := a) {key}Place",
                "  have fits : ∀ i ∈ blockIndices, i < count := by decide +kernel",
                "  exact ⟨fun i hi => allWords i (fits i hi), fun i hi => ⟨_, allWords i hi⟩⟩",
            ]
        else:
            lines.append(f"  exact {key}.code (a := a) {key}Place")
        lines += [
            "",
            f"theorem {key}Bound {{c : PlanContext}} (hc : c.base = Shared.base) :",
            "    ∀ i < count, Gen.Width.access c (pcAt (Shared.base listing) i) =",
            f"      some (operands i, Gen.Width.width{name} i) := by",
            "  have mem : listing ∈ Gen.Width.texts := by",
            "    unfold Gen.Width.texts",
            "    exact " + "List.mem_cons_of_mem _ (" * index + "List.mem_cons_self" + ")" * index,
            "  exact placedRow hc mem",
        ]
        for i, child in calls:
            lines += [
                "",
                f"theorem {key}Call{i} :",
                f"    Table.destination (pcAt (Shared.base listing) {i}) ((words {i}).extractLsb' 0 26) =",
                f"      Shared.base Gen.{child}.listing + Gen.{child}.entry := by decide +kernel",
            ]
        lines += ["", f"end {ns}", "end", ""]
        with (out / f"{name}.lean").open("x", encoding="utf-8") as f:
            f.write("\n".join(lines))
