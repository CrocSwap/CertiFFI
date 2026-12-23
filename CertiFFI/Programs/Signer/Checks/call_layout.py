# SPDX-License-Identifier: Apache-2.0
"""Emit the placement obligations selected by the shared trial inventory."""
from generate import require
from walk_gen.ct0 import _camel_name
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS
from walk_gen.safety.layout import emit_call, emit_page, emit_return, footprint

PROGRAM = "CertiFFI.Programs.Signer.Function"
OWNER = PROGRAM + ".CTKernel.CallSafety"
NS = OWNER + ".Gen"
GENERIC = "CertiFFI.Card.Entry.CallSafety"
ENV = "imageEnv witnessLayout a witnessImage"
PLAN = "EnvelopePlan.access c"
ARGS = "{c : CT0Route.Context} (hc : c.base = Shared.base) (a : CtSignArgs)"


def _module(deps, pieces):
    imports = "".join(f"public import {m}\n" for m in deps)
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
{imports}
@[expose] public noncomputable section
namespace {NS}
open {GENERIC} {GENERIC}.Layout
open {PROGRAM}.Card.CTKernel
open Standalone
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

""" + "\n".join(pieces) + f"\nend {NS}\nend\n"


def _listing(spec):
    return f"{PROGRAM}.CTKernel.Gen.{_camel_name(spec.symbol)}.listing"


def _pc(t, i):
    return f"pc (Shared.base {t}) {t} {i}"


def _placed(j, t):
    return f"""theorem placed{j} {ARGS} :
    Placed ({PLAN}) ({ENV}) (Shared.base {t}) {t} (Indexed.width {t}) := by
  refine {OWNER}.Layout.placed hc ?_ a ?_
  · simp only [EnvelopePlan.texts, Indexed.texts, List.mem_cons, eq_self, true_or, or_true]
  · decide +kernel
"""


def emit(functions, specs, census):
    require(len(functions) == len(specs), "symbol table length mismatch")
    used, grouped = footprint(functions, census["required"], census["edges"])
    texts = {j: _listing(specs[j]) for j in used}
    require(len(set(texts.values())) == len(used), "ambiguous listing names")
    out = {}
    base = NS.replace(".", "/") + "/"
    for j, t in texts.items():
        deps = [OWNER+".Layout", GENERIC+".LayoutEdge"]
        pieces = [_placed(j, t)]
        rows = [decode(specs[j].symbol, i, w, ALL_ENCODINGS)
                for i, w in enumerate(functions[j]["words"])]
        returns = [i for i, r in enumerate(rows) if r.tag == "ret" and r.fields == (30,)]
        require(returns, f"no X30 return for symbol {j}")
        for i in returns:
            pieces.append(emit_return(j, i, args=ARGS, plan=PLAN, env=ENV,
                                      pc=_pc(t, i), bindings="hc a"))
        for i, r in enumerate(rows):
            if r.tag == "adrp":
                require(i+1 < len(rows) and rows[i+1].tag == "addImm",
                        f"unsupported page consumer at {j}/{i}")
                # The trial has one named global. Lean checks the actual address
                # against the loaded image and rejects an unmatched reference.
                deps.extend([GENERIC+".LayoutPage", OWNER+".Grants"])
                pieces.append(emit_page(j, i, rows, base="Shared.base "+t, text=t,
                                        root=OWNER+".Layout.firstRow Shared.layout"))
        out[base+f"Placement{j}.lean"] = _module(dict.fromkeys(deps), pieces)
    for j, calls in grouped.items():
        imports = [NS+f".Placement{k}" for k in sorted({j} | {k for _, k in calls})]
        pieces = [emit_call(j, i, k, args=ARGS, plan=PLAN, env=ENV, pc=_pc(texts[j], i),
                            dest=f"Shared.base {texts[k]} + {texts[k]}.entry",
                            bindings="hc a", good=f"({ENV}).Safe") for i, k in calls]
        out[base+f"Edge{j}.lean"] = _module(imports, pieces)
    return out


def return_checks(specs, census):
    """Instantiate both return controls from the same selected edges."""
    chosen = census["selected"]
    deps = [GENERIC + ".ReturnChecks"]
    pieces = []
    for caller, i in sorted(chosen):
        target = census["edges"][caller, i]
        source = _pc(_listing(specs[caller]), i)
        text = _listing(specs[target])
        deps.append(NS + f".Edge{caller}")
        pieces.append(f"""theorem mutations{caller}_{i} {ARGS} (good : ({ENV}).Safe) :
    Return.Mutations ({PLAN}) ({ENV}) ({source}) (Shared.base {text} + {text}.entry) :=
  (call{caller}_{i} hc a good).1.mutations
""")
    return {NS.replace(".", "/") + "/ReturnChecks.lean":
            _module(dict.fromkeys(deps), pieces)}
