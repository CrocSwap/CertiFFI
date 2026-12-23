# SPDX-License-Identifier: Apache-2.0
"""Instantiate linked caller rows, returns and separation at every incoming BL."""
from .cli import camel_name
from .encodings import require
from .record_sites import plain_guard


def generate(program, kernel, out, selected):
    ns = program.gen + ".PilotSites"
    header = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
             f"public import {program.card}.LinkedPlan",
             *(f"public import {program.gen}.Placed.{camel_name(s)}" for s in selected),
             "", "@[expose] public noncomputable section", f"namespace {ns}",
             f"open {program.card} {program.card}.Symbols",
             "open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep",
             "open CertiFFI.Card.Entry CalleeFrame OSWitness.Machine",
             "set_option autoImplicit false", "set_option maxRecDepth 40000",
             "set_option maxHeartbeats 4000000", ""]
    parts = []
    for index, (sym, rows) in enumerate(kernel.rows.items()):
        calls = [(i, kernel.edges[sym, i], r.fields[0]) for i, r in enumerate(rows)
                 if r.tag == "bl" and kernel.edges[sym, i] in selected]
        if not calls:
            continue
        name = camel_name(sym)
        for offset in range(0, len(calls), 2):
            part = name + str(offset // 2)
            lines = header + [f"namespace From{name}", f"open {program.gen}.{name}",
                      f"abbrev atIndex{part} (i : Nat) := Shared.base listing + entry + BitVec.ofNat 64 (4 * i)",
                      f"private theorem mem{part} : listing ∈ Gen.Width.texts := by",
                      "  unfold Gen.Width.texts",
                      "  exact " + "List.mem_cons_of_mem _ (" * index + "List.mem_cons_self" + ")" * index, ""]
            for i, child, imm in calls[offset:offset+2]:
                last = len(kernel.rows[child])-1
                require(i+1 < len(rows) and kernel.rows[child][last].tag == "ret", "invalid return shape")
                ch = camel_name(child)
                key = ch[0].lower()+ch[1:]
                lines += [f"namespace Call{i}", f"abbrev env (a : {program.image_args}) := imageEnv KernelImage.layout a KernelImage.image", f"abbrev pc := atIndex{part} {i}",
                          f"abbrev target := Gen.{ch}Blocks.pcAt (Shared.base Gen.{ch}.listing)",
                          f"private theorem pair : WordChunk (entry.toNat - Gen.Image.textVaddr) words {i} 2 :=",
                          "  WordChunk.checked (by decide +kernel)", ""]
                for j, label, addr in [(0, "callWord", "pc"), (1, "resume", "(pc + 4#64)")]:
                    lines += [f"theorem {label} (a : {program.image_args}) : (env a).code {addr} (words {i+j}) := by",
                              f"  have h := pair {j} (by decide)",
                              f"  exact ⟨h.2, entry.toNat - Gen.Image.textVaddr + 4*{i+j}, by decide +kernel,",
                              "    by decide +kernel, by decide +kernel, h.1⟩", ""]
                lines += [f"theorem site (a : {program.image_args}) : BlSite (env a) pc (target 0) (words {i}) {imm} :=",
                          f"  ⟨callWord a,⟨_,{key}.code (a := a) {key}Place 0 (by decide)⟩,",
                          "    continues_of_ok (by decide +kernel),by decide +kernel,by decide +kernel,",
                          "    by decide +kernel,by decide +kernel,by decide +kernel⟩", "",
                          "theorem row {c : PlanContext} (hc : c.base = Shared.base) :",
                          f"    Gen.Width.access c pc = some (.bl {imm},8) :=",
                          f"  placedRow hc mem{part} {i} (by decide)", "",
                          f"theorem plain : {plain_guard(f'(words {i})')} := by decide +kernel",
                          "theorem low : (pc + 4#64).toNat < 2^55 := by decide +kernel",
                          f"theorem back (a : {program.image_args}) : RetSite (env a) (target {last}) (pc + 4#64) :=",
                          f"  ⟨{key}.code (a := a) {key}Place {last} (by decide),⟨_,resume a⟩,low⟩", "",
                          f"theorem clear : ∀ i < {last+1}, target i ≠ pc + 4#64 := by",
                          f"  have ok : (List.range {last+1}).all (fun i => decide (target i ≠ pc + 4#64)) = true :=",
                          "    by decide +kernel",
                          "  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))",
                          f"end Call{i}", ""]
            lines += [f"end From{name}", "", f"end {ns}", "end", ""]
            parts.append(part)
            target = out / "PilotSites" / (part + ".lean")
            target.parent.mkdir(exist_ok=True)
            with target.open("x", encoding="utf-8") as f:
                f.write("\n".join(lines))
    lines = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
             *(f"public import {ns}.{part}" for part in parts), ""]
    with (out / "PilotSites.lean").open("x", encoding="utf-8") as f:
        f.write("\n".join(lines))
