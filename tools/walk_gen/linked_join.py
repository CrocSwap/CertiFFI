# SPDX-License-Identifier: Apache-2.0
"""Compose linked straight-line calls and returns with a counted WP."""
from .cli import camel_name
from .encodings import require


def emit(program, kernel, out, symbols):
    costs = {}
    for sym in symbols:
        name = camel_name(sym)
        key = name[0].lower() + name[1:]
        rows = kernel.rows[sym]
        end = len(rows)-1
        require(rows[end].tag == "ret" and rows[end].fields == (30,) and
                all(r.flow == "next" or r.tag == "bl" for r in rows[:-1]), "expected straight calls")
        calls = [(i, kernel.edges[sym, i], r.fields[0]) for i, r in enumerate(rows) if r.tag == "bl"]
        costs[sym] = len(rows) + sum(costs[c] for _, c, _ in calls)
        imports = [f"{program.gen}.{name}Seg{j}" for j in range(len(calls)+1)]
        imports += sorted({f"{program.gen}.Joined.{camel_name(c)}" for _, c, _ in calls})
        ns = f"{program.gen}.Joined.{name}"
        lines = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module",
                 f"public import {program.gen}.Placed.{name}",
                 *(f"public import {p}" for p in imports), "",
                 "@[expose] public noncomputable section", f"namespace {ns}",
                 f"open {program.card} {program.card}.Symbols",
                 f"open {program.gen}.{name} {program.gen}.{name}Blocks",
                 "open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep",
                 "open CertiFFI.Card.Entry CalleeFrame OSWitness.Machine",
                 f"open {program.namespace}.{program.recorded_module}",
                 "set_option autoImplicit false", "set_option maxRecDepth 40000",
                 "set_option maxHeartbeats 4000000", "",
                 f"abbrev cycles : Nat := {costs[sym]}", "abbrev bias := Shared.base listing", "abbrev pc := pcAt bias",
                 f"abbrev env (a : {program.image_args}) := imageEnv KernelImage.layout a KernelImage.image", "",
                 f"theorem code (a : {program.image_args}) : ∀ i < count, (env a).code (pc i) (words i) :=",
                 f"  {key}.code (a := a) {key}Place", ""]
        children = sorted({camel_name(c) for _, c, _ in calls})
        lines += ["structure Covers (p : VA → Prop) : Prop where",
                  "  here : ∀ i < count, p (pc i)",
                  *(f"  via{c} : Joined.{c}.Covers p" for c in children), "",
                  "abbrev Clear (stop : VA) := Covers (· ≠ stop)", "",
                  "theorem universal : Covers (fun _ => True) :=",
                  "  ⟨" + ",".join(["fun _ _ => trivial"] + [f"Joined.{c}.universal" for c in children]) + "⟩", ""]
        wp, proof = [], []
        for j in range(len(calls)+1):
            wp.append(f"{name}Recorded.pre{j} (env a) P bias")
            proof.append(f"{name}Recorded.blockSound{j} w ({key}Code a) rows")
            if j == len(calls):
                break
            i, child, imm = calls[j]
            ch = "Joined." + camel_name(child)
            last = len(kernel.rows[child])-1
            lines += [f"theorem call{i} (a : {program.image_args}) : BlSite (env a) (pc {i}) ({ch}.pc 0) (words {i}) {imm} :=",
                      f"  ⟨code a {i} (by decide),⟨_,{ch}.code a 0 (by decide)⟩,continues_of_ok (by decide +kernel),",
                      "    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩",
                      f"theorem back{i} (a : {program.image_args}) : RetSite (env a) ({ch}.pc {last}) (pc {i+1}) :=",
                      f"  ⟨{ch}.code a {last} (by decide),⟨_,code a {i+1} (by decide)⟩,by decide +kernel⟩", ""]
            wp.extend([f"bl {imm}", f"{ch}.pre a P (pc {i+1})"])
            proof.extend([f"link w (call{i} a) (rows {i} (by decide)) (by decide +kernel)",
                          f"{ch}.soundWith dis hc P (back{i} a) cover.via{camel_name(child)} same"])
        pred, term = "ret dst", f"returning w site (rows {end} (by decide))"
        for x, y in reversed(list(zip(wp, proof))):
            pred = f"seq ({x}) (\n    {pred})"
            term = f"({y}).chain (\n    {term})"
        lines += [f"def pre (a : {program.image_args}) (P : VA → Prop) (dst : VA) : WP :=", "  "+pred, "",
                  f"theorem soundWith {{a : {program.image_args}}} {{c : PlanContext}} {{dst : VA}} {{plan : AccessPlan}} {{p : VA → Prop}}",
                  f"    (dis : {program.image_disjoint} KernelImage.layout a) (hc : c.base = Shared.base)",
                  f"    (P : VA → Prop) (site : RetSite (env a) (pc {end}) dst)",
                  "    (cover : Covers p) (same : ∀ q, p q → plan q = Gen.Width.access c q) :",
                  f"    Sound (env a) plan P {costs[sym]} (pc 0) dst (pre a P dst) := by",
                  "  have w : World (env a) plan P := ⟨imageEnv_safe dis,imageEnv_det dis⟩",
                  "  have rows : ∀ i < count, plan (pc i) = some (operands i,8) :=",
                  f"    fun i hi => (same _ (cover.here i hi)).trans ({key}Bound hc i hi)",
                  "  exact "+term, "",
                  f"theorem sound {{a : {program.image_args}}} {{c : PlanContext}} {{dst : VA}}",
                  f"    (dis : {program.image_disjoint} KernelImage.layout a) (hc : c.base = Shared.base)",
                  f"    (P : VA → Prop) (site : RetSite (env a) (pc {end}) dst) :",
                  f"    Sound (env a) (Gen.Width.access c) P {costs[sym]} (pc 0) dst (pre a P dst) := by",
                  "  exact soundWith dis hc P site universal (fun _ _ => rfl)", "", f"end {ns}", "end", ""]
        (out / "Joined").mkdir(exist_ok=True)
        with (out / "Joined" / (name+".lean")).open("x", encoding="utf-8") as f:
            f.write("\n".join(lines))
