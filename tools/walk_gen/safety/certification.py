# SPDX-License-Identifier: Apache-2.0
"""Assemble checked instruction paths for symbols declared in a Lean source."""
import re

from . import (array_fold, call_paths, divide_value, exit_spec, known_call, known_return, linked, record_spec, scalar,
               scalar_flow, scalar_path, struct_flow, struct_spec, table_lookup, table_spec, typed_spec, value_loop,
               witnesses, write_spec)
from .compose import Gap, compose, scalar_imports
from . import local_dispatch, word_checks
from .compose_render import branch_check, branch_checks
from .loop_paths import Segment


def plan(fn, interface):
    if isinstance(interface, table_spec.Interface):
        return table_lookup.plan(fn, interface)
    if isinstance(interface, value_loop.ValueInterface):
        inputs = {r: name for name, _, r, _ in interface.arguments}
        inputs.update({n: name + ".length" for name, _, _, n in interface.arguments if n is not None})
        program = compose(fn.rows, inputs=inputs, value_result=interface.result)
        if len(program.skeleton.carried) != len(interface.values):
            raise Gap(program.skeleton.head, "loop", "binding",
                      f"expected {len(program.skeleton.carried)} carried values")
        return program
    if isinstance(interface, struct_spec.StructInterface):
        return struct_flow.program(fn.rows, interface.scalar_inputs)
    ptr, bound = interface.input, interface.length
    if getattr(interface, "calls", False) and not known_return.returns(fn):
        # The header has no loop clause, so without a frame it is that of a search.
        raise ValueError(f"in {fn.name}: expected frame 0. Only an array function that calls others with bl can have a frame")
    if bound is None or getattr(interface, "calls", False):
        if call_paths.selects(fn, interface):
            return call_paths.plan(fn, interface)
    if isinstance(interface, record_spec.RecordInterface):
        return compose(fn.rows, inputs={ptr: "ptr", bound: "n", interface.selector: "key"},
                       count_reg=bound)
    if bound is None:
        if local_dispatch.selects(fn.rows, interface):
            return local_dispatch.plan(fn.rows, interface)
        return (known_return if known_return.returns(fn) else known_call).plan(fn, interface)
    # An end pointer remains an address term in the access window.
    inputs = {ptr: "ptr", bound: "limit" if interface.end else "n"}
    inputs.update({r: f"arg{r}" for r in interface.parameters})
    return compose(fn.rows, inputs=inputs, count_reg=None if interface.end else bound)


REVERSE = "CertiFFI.Card.Entry.CallSafety.ReverseValue"


def cases(elf, source):
    """Combinations of decisions in each declared function that is proved block by block."""
    if struct_spec.declared(source):
        _, interfaces = struct_spec.interfaces(source)
        return {name: scalar_flow.cases(fn.rows) for name, fn in linked.load_image(elf, interfaces).items()}
    _, interfaces = typed_spec.interfaces(source, strict=True)
    return {name: scalar_flow.cases(fn.rows) for name, fn in linked.load_image(elf, interfaces).items()
            if blocks(fn, interfaces[name])}


def divided(elf, source):
    """The declared functions that may divide by a constant, each with the steps that close its goal."""
    if struct_spec.declared(source):  # The struct comparison has no steps for divisions yet: its goal stays open.
        return {}
    _, interfaces = typed_spec.interfaces(source, strict=True)
    return {name: divide_value.closing(fn.rows, scalar_flow.cases(fn.rows)) for name, fn in linked.load_image(elf, interfaces).items()
            if interfaces[name].length is None and divide_value.divides(fn.rows)}


def blocks(fn, interface):
    """Whether a scalar function needs the block proofs."""
    return (interface.length is None and not fn.calls and not local_dispatch.selects(fn.rows, interface)
            and not scalar_path.covers(tuple(fn.rows), interface))


def path_source(fn, program, *, finish=False):
    branches = sorted({i for p in program.paths if program.edges_together or isinstance(p, Segment)
                       for i in p.words if fn.rows[i].tag in ("condBranch", "cbz")})
    checks = branch_checks(fn.rows, branches) if program.edges_together else [branch_check(i, fn.rows[i]) for i in branches]
    return "\n".join([word_checks.theorems(program), *checks, *(program.render(path, image_type="Image", base=f"img.{fn.name}PC", finish=finish)
                                 for path in program.paths)])


# Check constant register bounds before general arithmetic in a large local context.
BOUNDS = "local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)"


def _with_bounds(body):
    """The rule at the start of each outer namespace. There the name that Lean gives it belongs to the program, and `local`
    ends with the namespace."""
    lines, inside = [], None
    for line in body.split("\n"):
        lines.append(line)
        if inside is None and line.startswith("namespace "):
            inside = line.removeprefix("namespace ")
            lines.append(BOUNDS)
        elif line == f"end {inside}":
            inside = None
    return "\n".join(lines)


def module(imports, body):
    header = "\n".join("public import " + name for name in imports)
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
{header}

@[expose] public noncomputable section
{_with_bounds(body.rstrip())}
end
"""


def section(namespace, body):
    return f"""namespace {namespace}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

{body.rstrip()}

end {namespace}
"""


def _paths(namespace, layout, functions, programs, *, finish=False, local=()):
    blocks = [linked.emit_image(functions, namespace, layout),
              section(namespace, typed_spec.emit_common())]
    for name, fn in functions.items():
        program = programs[name]
        source = path_source(fn, program, finish=finish or name in local)
        blocks.append(section(f"{namespace}.{layout}.{name}", source))
    imports = ("CertiFFI.Card.Entry.CallSafety." + name for name in
               ("Certify", "LayoutPlan", "Loop", "LoopControl", "TransferOps", "ByteAccess",
                "Finish", "LoopEnd", "LoopBranch", "LoopArray", "LoadPost", "Return"))
    extra = sorted({name for p in programs.values() for name in scalar_imports(p)})
    if any(row.tag in ("cbnz", "tbz", "tbnz") for fn in functions.values() for row in fn.rows):
        extra.append("CertiFFI.Card.Walk.OpStepBranch")
    if finish:
        extra.append("CertiFFI.Card.Entry.CallSafety.LoopJoin")
    if any(row.tag == "stpPre" for fn in functions.values() for row in fn.rows):
        extra.append("CertiFFI.Card.Entry.CallSafety.SavePair")
    names = [*imports, *extra]
    if local:
        names = list(dict.fromkeys([*names, *local_dispatch.IMPORTS]))
    return module(names, "\n".join(blocks))


def _reduction(fn, interface, program, *, callee=None):
    if local_dispatch.selects(fn.rows, interface):
        spec = typed_spec.emit(fn.rows, interface, steps=local_dispatch.COST)
        return spec + "\n" + local_dispatch.reduction(fn.rows, interface, program)
    if interface.length is None:
        if callee is None:
            steps, proof = scalar.reduction(fn.rows, interface, program)
        else:
            facts = known_return.leaf(fn, interface, program, callee)
            if callee.exact or interface.frame:
                steps, proof = scalar.reduction(fn.rows, interface, program)
                proof += "\n" + facts
            else:
                steps, proof = scalar_path.reduction(fn.rows, interface, program, callee=facts)
        spec = typed_spec.emit(fn.rows, interface, steps=steps)
    else:
        fold = array_fold.analyze(program, interface)
        view = record_spec if isinstance(interface, record_spec.RecordInterface) else typed_spec
        spec = view.emit(fn.rows, interface, steps=fold.steps)
        proof = array_fold.emit(fold)
    return spec + "\n" + proof


def form(text):
    """Both readers must recognize pointer-returning searches before writable arrays."""
    if struct_spec.declared(text):
        return "struct"
    if table_spec.declared(text):
        return "table"
    if value_loop.declared(text):
        return "values"
    if record_spec.declared(text):
        return "record"
    if typed_spec.array_caller(text):
        return None
    return "search" if exit_spec.matches(text) else write_spec.form(text)


def listings(elf, source, names):
    """The functions as Gen.Paths lists them, with the alignment that each access requires."""
    from .matrix import declarations
    functions = linked.load_image(elf, names)
    if len(declarations(source)) == 1 and form(source) == "table":
        from dataclasses import replace
        (name, abi), = table_spec.interfaces(source)[1].items()
        fn = functions[name]
        program = plan(fn, abi)
        functions[name] = replace(fn, widths=tuple(1 if i in program.byte_aligned_loads else w
                                                  for i, w in enumerate(fn.widths)))
    return functions


def generate(elf, source, namespace, *, author_module=None, author_namespace="", by_hand=False):
    """Generate all obligations from one decoding, before writing any files."""
    from .matrix import declarations
    if by_hand:
        from . import hand
        layout, interfaces = typed_spec.interfaces(source, strict=True)
        return hand.modules(linked.load_image(elf, interfaces), interfaces, namespace, layout,
                            author_module=author_module, author_namespace=author_namespace)
    kind = form(source) if len(declarations(source)) == 1 else None
    if kind == "table":
        layout, interfaces = table_spec.interfaces(source)
        (name, abi), = interfaces.items()
        functions = listings(elf, source, interfaces)
        fn = functions[name]
        program = plan(fn, abi)
        paths = _paths(namespace, layout, functions, {name: program})
        body = table_lookup.reduction(fn, abi, program)
        image = module([namespace + ".Gen.Paths", "CertiFFI.Card.Entry.CallSafety.LoopScalar",
                        "CertiFFI.Card.Entry.CallSafety.Table", *([REVERSE] if any(row.tag == "rev" for row in fn.rows) else [])],
                       section(f"{namespace}.{layout}.{name}", body))
        modules = {"Paths": paths, "Image": image}
        if author_module is not None:
            from . import table_witnesses
            witness = table_witnesses.emit(fn, abi, namespace, layout, author_namespace=author_namespace,
                                           byte_bases=table_lookup.byte_bases(program))
            modules |= _witness_modules(namespace, author_module, witness, platform="PlatformTable")
        return modules
    if kind == "values":
        layout, interfaces = value_loop.interfaces(source)
        name, = interfaces
        fn = linked.load_image(elf, interfaces)[name]
        abi = interfaces[name]
        program = plan(fn, abi)
        modules = value_modules(namespace, layout, fn, abi, program)
        if author_module is not None:
            body = witnesses.emit_witnesses({name: fn}, interfaces, namespace, layout,
                                            author_namespace=author_namespace)
            modules |= _witness_modules(namespace, author_module, body)
        return modules
    if kind == "struct":
        return _generate_struct(elf, source, namespace, author_module=author_module, author_namespace=author_namespace)
    if kind == "search":
        return _generate_search(elf, source, namespace, author_module=author_module,
                                author_namespace=author_namespace)
    record = kind == "record"
    if kind and not record:
        return _generate_written(elf, source, namespace, author_module=author_module,
                                 author_namespace=author_namespace, form=kind)
    layout, interfaces = (record_spec.interfaces(source) if record else
                          typed_spec.interfaces(source, strict=True))
    functions = linked.load_image(elf, interfaces)
    programs = {name: plan(fn, interfaces[name]) for name, fn in functions.items()}
    local = {name for name, fn in functions.items()
             if local_dispatch.selects(fn.rows, interfaces[name])}
    paths = _paths(namespace, layout, functions, programs, finish=record, local=local)
    reductions, contracts = [], {}
    # Callers with branches or with an array. They use the certificate of some callees and nothing else of them.
    branching = {name for name, fn in functions.items() if not record and call_paths.selects(fn, interfaces[name])}
    # Callees that return to a certified caller. They get more theorems.
    called = {call.callee for name, fn in functions.items() for call in fn.calls if not call.tail
              and not (name in branching and call_paths.by_certificate(interfaces[call.callee]))}
    public = {}    # Contracts of the array functions, for the callers in `branching`.
    for name, fn in functions.items():
        program = programs[name]
        try:
            if known_return.returns(fn):
                for site in fn.calls:
                    if site.callee in local:
                        raise Gap(site.word, site.tag, "call", f"in {name}: {site.callee} looks up a table on its "
                                  "stack. A caller that continues after such a function is not supported yet")
                    if site.callee in branching and name not in branching:
                        raise Gap(site.word, site.tag, "call", f"in {name}: {site.callee} has branches around its calls "
                                  "or takes an array. A caller that continues after it is not supported yet")
                if name in branching:
                    _, body = call_paths.reduction(call_paths.Paths(
                        fn, interfaces[name], {**contracts, **public}, namespace, layout, program, author_namespace))
                    reductions.append(section(f"{namespace}.{layout}.{name}", body))
                    continue
                contracts[name], body = known_return.reduction(
                    known_return.Returning(fn, interfaces[name], contracts, namespace, layout, program, author_namespace),
                    name in called)
            elif fn.calls:
                known_call.refuse_frames(fn, interfaces)
                child = contracts.get(fn.calls[0].callee)
                if child is None:
                    raise Gap(fn.calls[0].word, fn.calls[0].tag, "call",
                              f"in {name}: {fn.calls[0].callee} must take and return scalars")
                contracts[name], body = known_call.reduction(
                    known_call.Tail(fn, interfaces[name], child, namespace, layout, program, author_namespace))
            else:
                callee = None
                if branching and interfaces[name].length is not None:
                    public[name] = call_paths.array_contract(fn, interfaces[name])
                if interfaces[name].length is None and name not in local:
                    contracts[name] = known_call.leaf(fn, interfaces[name],
                                                      scalar.reduction(fn.rows, interfaces[name], program)[0])
                    if name in called:
                        callee = contracts[name]
                body = _reduction(fn, interfaces[name], program, callee=callee)
        except Gap as gap:
            if gap.paths:
                raise
            raise gap.on_paths(p for p in program.paths if gap.word in p.words) from gap
        except ValueError as exc:
            raise ValueError(f"in {name}: {exc}") from exc
        reductions.append(section(f"{namespace}.{layout}.{name}", body))
    imports = [namespace + ".Gen.Paths", "CertiFFI.Card.Entry.CallSafety.LoopScalar",
               "CertiFFI.Card.Entry.CallSafety.LoopFold"]
    if not record and any(blocks(fn, interfaces[name]) for name, fn in functions.items()):
        imports.append("CertiFFI.Card.Entry.CallSafety.BranchValue")
    if not record and any(interfaces[name].length is None and divide_value.divides(fn.rows)
                          for name, fn in functions.items()):
        imports.append(divide_value.LIBRARY)
    if not record and any(interfaces[name].length is None and any(row.tag == "rev" for row in fn.rows)
                          for name, fn in functions.items()):
        imports.append(REVERSE)
    if any(fn.calls for fn in functions.values()):
        imports.append(known_call.LIBRARY)
    if called or branching:
        imports.append(known_return.LIBRARY)
    if branching:
        # Not Claim itself: acceptance allows no direct import of it, and PathCalls brings it (through ComesBack).
        imports += [call_paths.LIBRARY]
    if record:
        imports.append("CertiFFI.Card.Entry.CallSafety.LoopCompare")
    if any(getattr(abi, "frame", 0) for abi in interfaces.values()):
        imports.append("CertiFFI.Card.Entry.CallSafety.FrameSlots")
    if any(w.index is not None for p in programs.values() for w in p.windows.values()):
        imports.append("CertiFFI.Card.Walk.Uxtx")
    image = module(imports,
                   "\n".join(reductions))
    modules = {"Paths": paths, "Image": image}
    if author_module is not None:
        # The public author file uses ordinary Lean imports. Its client must too.
        for part in author_module.split("."):
            linked._ident(part)
        if record:
            from . import record_witnesses
            (name, abi), = interfaces.items()
            tag = array_fold.analyze(programs[name], abi).view.tag
            body = record_witnesses.emit(functions[name], abi, tag, namespace, layout, author_namespace)
        else:
            body = witnesses.emit_witnesses(functions, interfaces, namespace, layout,
                                            author_namespace=author_namespace)
        framed = any(getattr(abi, "frame", 0) for abi in interfaces.values())
        modules |= _witness_modules(namespace, author_module, body,
                                    platform="PlatformStack" if framed else "PlatformEntry")
    return modules


_CASE_LINE = re.compile(r"^(?:namespace (?P<open>\S+)|end (?P<close>\S+)|theorem witnessed : Result "
                        r"(?P<cert>_root_\.\S+\.certified) :=\s+concrete_run (?P=cert))\n?", re.M)


def _witness_modules(namespace, author_module, body, *, platform="PlatformEntry"):
    """Put the examples in `Cases`, without the author's file, and their last theorems in `Witnesses`.

    Lean prefers a name at the root to one that an `open` shortens. So text that is read after the
    author's file may only use full names, or the author could decide what it says.
    """
    for part in author_module.split("."):
        linked._ident(part)
    scopes, cases, results, at = [], [], [], 0
    for m in _CASE_LINE.finditer(body):
        if m["open"]:
            scopes.append(m["open"])
        elif m["close"]:
            if not scopes or scopes.pop() != m["close"]:
                raise ValueError("the example module has unbalanced namespaces")
        else:
            case = "_root_." + ".".join(scopes)
            results.append(f"theorem {case}.witnessed : {case}.Result {m['cert']} :=\n"
                           f"  {case}.concrete_run {m['cert']}\n")
            cases.append(body[at:m.start()])
            at = m.end()
    cases = "".join(cases) + body[at:]
    if scopes or not results or ".certified" in cases or len(results) != len(re.findall(r"^def Result\b", cases, re.M)):
        raise ValueError("the examples are not separate from the certificate")
    # A caller states that its claim can be met; the statements are in the module of `Claim.ArrayCalls`.
    claims = ("import CertiFFI.Card.Entry.CallSafety.ArrayCalls\n"
              if re.search(r"Claim\.(ArrayCalls|Calls|Scalar)\.Satisfiable", cases) else "")
    return {"Cases": f"""/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.{platform}
{claims}import {namespace}.Gen.Image

noncomputable section
{cases.rstrip()}
end
""", "Witnesses": f"""/- SPDX-License-Identifier: Apache-2.0 -/
import {namespace}.Gen.Cases
import {author_module}

{chr(10).join(results)}"""}


def _generate_written(elf, source, namespace, *, author_module, author_namespace="", form):
    """Reduce a single declared output and optionally witness its certificate."""
    if form == "fixed":
        from . import fixed_fold as fold, fixed_witnesses as examples
        stores = ("StoreListWords", "LoopBitfield")
    elif form == "overlap":
        from . import add_fold as fold, add_witnesses as examples
        stores = ("StoreListAdd",)
    elif form == "map":
        from . import map_fold as fold, map_witnesses as examples
        stores = ("StoreMapValue",)
    else:
        raise ValueError("unknown writable interface")
    layout, interfaces = write_spec.interfaces(source, form)
    functions = linked.load_image(elf, interfaces)
    (name, abi), = interfaces.items()
    fn = functions[name]
    if form == "fixed":
        program = compose(fn.rows, inputs={abi.target: "ptr"})
        dest = fold.Fixed(abi.target, 4, 4)
    elif form == "map":
        inputs = {x.reg: f"arg{x.index}" for x in abi.args} | {abi.bound: "limit" if abi.end else "n"}
        program = compose(fn.rows, inputs=inputs, count_reg=None if abi.end else abi.bound)
        dest = abi
    else:
        inputs = {abi.target: "dst", abi.argument: "arg", abi.length: "n"}
        program = compose(fn.rows, inputs=inputs, count_reg=abi.length)
        dest = fold.Arrays(abi.target, abi.argument, abi.length)
    plan = fold.analyze(program, dest)
    paths = _paths(namespace, layout, functions, {name: program}, finish=True)
    imports = [namespace + ".Gen.Paths"]
    imports.extend("CertiFFI.Card.Entry.CallSafety." + n for n in
                   (*stores, "LoopByte", "LoopControl", "LoopScalar"))
    if form == "fixed":
        imports.append("CertiFFI.Card.Rules.Release.Export.KitStpW")
    if form == "overlap" or any(w.index is not None for w in program.windows.values()):
        imports.append("CertiFFI.Card.Walk.Uxtx")
    reduction = fold.emit_reduction(plan, abi.lean_abi)
    if "StoreLoop.reverse" in reduction:
        imports.append(REVERSE)
    image = module(imports, section(f"{namespace}.{layout}.{name}", reduction))
    if author_module is None:
        return {"Paths": paths, "Image": image}
    for part in author_module.split("."):
        linked._ident(part)
    proof = examples.emit(fn, dest if form == "overlap" else plan, namespace, layout,
                          author_namespace=author_namespace)
    return {"Paths": paths, "Image": image,
            **_witness_modules(namespace, author_module, proof, platform="PlatformOutput")}


def _generate_struct(elf, source, namespace, *, author_module, author_namespace=""):
    """A function without a loop that reads structs through pointers."""
    from . import struct_witnesses
    layout, interfaces = struct_spec.interfaces(source)
    (name, abi), = interfaces.items()
    functions = linked.load_image(elf, interfaces)
    fn = functions[name]
    if fn.calls:
        raise Gap(fn.calls[0].word, fn.calls[0].tag, "call", "calls are not supported with structs yet")
    program = plan(fn, abi)
    paths = _paths(namespace, layout, functions, {name: program})
    imports = [namespace + ".Gen.Paths", *("CertiFFI.Card.Entry.CallSafety." + n for n in
               ("LoopScalar", "LoopFold", "BranchValue", "CompareValue", "StoreMapValue", "StructCertify", "StructRead"))]
    image = module(imports, section(f"{namespace}.{layout}.{name}", struct_flow.reduction(fn.rows, abi, program)))
    if author_module is None:
        return {"Paths": paths, "Image": image}
    body = struct_witnesses.emit(fn, abi, namespace, layout, author_namespace=author_namespace)
    return {"Paths": paths, "Image": image,
            **_witness_modules(namespace, author_module, body, platform="PlatformStruct")}


def value_modules(namespace, layout, fn, abi, program):
    """The same binding supplies both recorded paths and the value theorem."""
    from . import value_bounds, value_goals, value_link, value_segment, value_spec, value_trace, value_visit

    paths = _paths(namespace, layout, {fn.name: fn}, {fn.name: program}, finish=True)
    segments = value_trace.visits(program, abi)
    em = value_visit.Emitter(program, abi, segments)
    si = value_spec.Interface(em)
    blocks = [em.emit(), value_bounds.emit(em), value_bounds.safety(em), value_goals.emit(em), si.emit()]
    blocks.extend(value_segment.segment(si, s) for s in (segments.entry, *segments.bypass, *segments.body))
    blocks.append(value_link.emit(si))
    imports = [namespace + ".Gen.Paths"]
    imports.extend("CertiFFI.Card.Entry.CallSafety." + s for s in
                   ("ValueJoin", "FlagValue", "LoopScalar", "LoopBitfield"))
    if si.array:
        imports.append("CertiFFI.Card.Walk.Uxtx")
    if any("CallSafety.ValueSigned." in block for block in blocks):
        imports.append("CertiFFI.Card.Entry.CallSafety.ValueSigned")
    image = module(imports, section(f"{namespace}.{layout}.{fn.name}", "\n".join(blocks)))
    return {"Paths": paths, "Image": image}

def _generate_search(elf, source, namespace, *, author_module, author_namespace=""):
    """A loop over one or two read-only arrays that may leave at the first match."""
    from . import exit_fold, exit_witnesses
    layout, interfaces = exit_spec.interfaces(source)
    functions = linked.load_image(elf, interfaces)
    (name, search), = interfaces.items()
    fn = functions[name]
    program = compose(fn.rows, inputs=search.inputs)
    plan = exit_fold.analyze(program, search)
    paths = _paths(namespace, layout, functions, {name: program}, finish=True)
    imports = [namespace + ".Gen.Paths",
               *("CertiFFI.Card.Entry.CallSafety." + n for n in
                 ("LoopExit", "LoopExitValue", "ExitCertify"))]
    image = module(imports, section(f"{namespace}.{layout}.{name}", exit_fold.emit_reduction(plan)))
    if author_module is None:
        return {"Paths": paths, "Image": image}
    body = exit_witnesses.emit(fn, plan, namespace, layout, author_namespace=author_namespace)
    return {"Paths": paths, "Image": image, **_witness_modules(namespace, author_module, body)}
