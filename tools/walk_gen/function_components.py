# SPDX-License-Identifier: Apache-2.0
"""Render caller machinery from one schedule, separate from the frozen pilot.

Each requested root emits generic proof rules. Its transitive dependencies
supply the placed entries and shared access plan. The caller still owes the
actual initial state, block and child runs, loop preservation and return.
No files are installed and no proof of a function is synthesized here.
"""
from functools import partial

from .program import program
from .ct0_widths import width
from .region_scope import emit_region_scope
from .region_grants import render_grants
from .region_windows import render_windows
from .region_link import emit_placed_region, emit_region_link
from .function_adapter import emit_adapters
from .function_entry import _camel_name, emit_binding, emit_calls, emit_entry, emit_incoming, require
from .function_chain import chain_children, emit_chain, split_initialization
from .function_epilogue import emit_epilogue
from .function_field_chain import descent, emit_field_chain, live_parts
from .function_field_caller import emit_field_caller
from .function_field_groups import emit_grouped_body, emit_grouped_return, emit_grouped_chain
from .function_field_leaf import emit_field_leaf, emit_internal_leaf, emit_placed_leaf
from .function_leaf import emit_leaf
from .function_scalar_chain import emit_scalar_chain
from .function_scalar_frame import emit_framed_scalar
from .function_scalar_count import emit_counted_scalar
from .function_scalar_leaf import emit_scalar_leaf
from .function_limb_half import half_shape
from .function_point_caller import emit_point_caller, emit_point_sites
from .function_point_move import emit_move_sites, emit_point_move
from .function_sequence import emit_prologue, emit_sequence
from .function_live import emit_clear, emit_live
from .function_observe import emit_observe
from .function_persistence import emit_persistence
from .function_prefix import fields_for
from .function_schedule import schedules
from .function_spills import _layout, emit_spills
from .indexed_deck import emit_family_decks, emit_indexed_deck, emit_indexed_dispatch, emit_indexed_replay, emit_indexed_rows
from .store_coverage import emit_store_coverage
from .record_registry import Flow, emit_registered, register
from .record_body_env import emit_body_env
from .record_block import emit_recorded_blocks
from .record_region import emit_recorded_region
from .loop_access import emit_count_access
from .loop_bytes import emit_byte_bodies
from .loop_bindings import emit_call_edges, emit_counted_caller, emit_named_loop


def render_components(kernel, starts, specs, *, roots, field, sources, alignments=None,
                      optional_copies=None, common_plan=False, field_links=None, live=False, field_leaves=None,
                      scalar_leaves=(), incoming=False, field_callers=None, regions=None, families=None,
                      counted_callers=(), point_moves=None, field_chains=None, scalar_chains=(), scope_families=(),
                      point_chains=(), raw_frames=(), record_sources=(), scope_callers=(), indexed_replay=True,
                      pilot=(), output=None):
    """Return files relative to Function/. Reject partial or ambiguous input.

    field names the existing FE.Link entries. sources maps the other entries
    to their correctness theorems. alignments is keyed by (symbol, word index).
    optional_copies maps a root and loop head to the guarded input name.
    common_plan fixes the deck and adapter inventory across separate root builds.
    The empty root set then emits only the deck. field_links identifies the
    subset of FE entries with a semantic input adapter ready for use.
    regions maps a serial root to its functional source, typed windows and
    bindings for memory blocks, grant sources and optional subcall. incoming
    includes direct ordinary call sites and their region grants.
    pilot names entries with existing standalone call and binding proofs.
    indexed_replay adds per-listing replay proofs and their dispatch tables.
    Only ordinary listings participate; system steps use the envelope producer.
    output records ownership for projection from a full common rendering.
    """
    plans = schedules(kernel, starts, specs)
    field, roots = set(field), tuple(roots)
    require((roots or common_plan) and len(set(roots)) == len(roots) and set(roots) <= plans.keys(),
            "expected distinct scheduled roots")
    require(field.isdisjoint(sources) and field | set(sources) == plans.keys(),
            "need exactly one functional adapter per entry")
    links = field if field_links is None else set(field_links)
    require(links <= field, "unknown FE link")
    pilot = set(pilot)
    require(pilot <= links, "unknown pilot entry")
    leaves = dict(field_leaves or {})
    require(not leaves or (live and leaves.keys() <= field), "unknown field leaf")
    callers = dict(field_callers or {})
    require(not callers or (live and callers.keys() <= field - links - leaves.keys()), "unknown field caller")
    scalar_leaves = set(scalar_leaves)
    require(not scalar_leaves or (live and scalar_leaves <= sources.keys()), "unknown scalar leaf")
    point_chains, raw_frames = set(point_chains), set(raw_frames)
    moves = dict(point_moves or {})
    require(not moves or (live and moves.keys() <= sources.keys() and
            all(c in leaves for _, c in moves.values())), "unknown point move")
    counted_callers = set(counted_callers)
    require(not counted_callers or (live and counted_callers <= plans.keys() - links), "unknown counted caller")
    regions = dict(regions or {})
    require(not regions or (live and regions.keys() <= set(roots) & sources.keys()),
            "unused region description")
    scoped = register(plans, roots, families or {}, scope_families, record_sources,
                      scope_callers=scope_callers)
    require(not scoped or (live and scoped.keys() <= sources.keys() - counted_callers),
            "recorded caller needs a live scope")
    copies = dict(optional_copies or {})
    require(copies.keys() <= set(roots) and all(copies.values()), "unused copy description")
    wanted = set()
    todo = list(roots)
    while todo:
        sym = todo.pop()
        if sym not in wanted:
            wanted.add(sym)
            todo.extend(c for _, c in plans[sym].calls)
    if incoming:
        require(common_plan and live and roots, "incoming sites require live roots on the common plan")
    if not common_plan:
        plans = {s: p for s, p in plans.items() if s in wanted}
    overrides = dict(alignments or {})
    widths = {}
    for s in plans:
        widths[s] = tuple(width(r, overrides.pop((s, i), None))
                          for i, r in enumerate(kernel.rows[s]))
    require(not overrides, "unused site alignment")
    files = {} if output is None else output.files

    def emit(folder, stem, text, *, owner=None, incoming=False, common=False, entry=False):
        path = f"{folder}/{stem}.lean"
        require(path not in files, f"duplicate module {path}")
        if output is not None:
            output.add(path, text, owner=owner, incoming=incoming, common=common, entry=entry)
        else:
            files[path] = text

    card = "Card/CTKernel"
    standalone = card + "/Standalone"
    other = [p.spec for s, p in plans.items() if s not in field]
    if other and any(s not in field for s in wanted):
        emit(card, "JointFunctional", emit_adapters(other, {s.symbol: sources[s.symbol] for s in other}))
        if output is not None:
            output.share(card + "/JointFunctional.lean", sources)
    add = partial(emit, common=True)
    if families is None:
        add(standalone, "IndexedDeck", emit_indexed_deck(widths))
        if indexed_replay:
            add(standalone, "IndexedDispatch", emit_indexed_dispatch(widths))
    else:
        for mod, code in emit_family_decks(widths, families, replay=indexed_replay).items():
            add(standalone, mod, code)
    if scoped.keys() & set(scope_callers):
        emit(standalone, "BodyEnv", emit_body_env())
        if output is not None:
            output.share(standalone + "/BodyEnv.lean", scope_callers)
    sites = point_chains | moves.keys()
    mixed = {s for s in roots if live and not plans[s].spec.loops and
             any(c in sites for _, c in plans[s].calls) and _layout(plans[s], kernel.rows[s])[2]}
    snapshot_parents = {}
    for s in scoped:
        for _, c in plans[s].calls:
            if c in scalar_leaves:
                snapshot_parents.setdefault(c, set()).add(s)
    snapshot_leaves = snapshot_parents.keys()
    required_sites = {c for s in mixed for _, c in plans[s].calls if c in sites}
    for s, p in plans.items():
        name = _camel_name(s)
        if s in wanted:
            emit(standalone, name+"Entry", emit_entry(p.spec, p.depth, with_field=s in links), owner=s, entry=True)
            if live:
                emit(standalone, name+"Live", emit_live(p, plans), owner=s, entry=True)
                if (incoming and s in roots) or s in required_sites or s in snapshot_leaves:
                    emit(standalone, name+"Clear", emit_clear(p, plans), owner=s, incoming=True)
                    if output is not None and s in snapshot_parents:
                        output.share(f"{standalone}/{name}Clear.lean", snapshot_parents[s])
        emit(standalone, name+"IndexedRows", emit_indexed_rows(s, widths[s]), common=True)
        if indexed_replay:
            emit(standalone, name+"IndexedReplay", emit_indexed_replay(s), common=True)

    kept_moves = {c for s, p in plans.items() for pc, c in p.calls
                  if c in moves and kernel.rows[s][pc+1].tag != "addImm"}
    if incoming or mixed:
        for s, p in plans.items():
            children = tuple(dict.fromkeys(
                c for _, c in p.calls if (incoming and (c in roots or (s in scoped and c in snapshot_leaves)))
                or (s in mixed and c in sites)))
            if not children:
                continue
            name = _camel_name(s)
            if s not in wanted:
                emit(standalone, name+"Entry", emit_entry(p.spec, p.depth, with_field=s in links), owner=s, entry=True)
            for c in children:
                add = partial(emit, owner=c, incoming=True)
                add(standalone, name+"To"+_camel_name(c), emit_incoming(p, plans[c], kernel.rows[s]))
                if c in point_chains:
                    add(standalone, name+"Resume"+_camel_name(c), emit_point_sites(
                        p, plans[c], plans, kernel.rows[s], sources[c], keep=True))
                if c in moves:
                    add(standalone, name+"Resume"+_camel_name(c), emit_move_sites(
                        p, plans[c], kernel.rows[s], moves[c], keep=c in kept_moves))

    groups = dict(field_chains or {})
    require(not point_chains or (live and point_chains <= sources.keys() - moves.keys()),
            "unknown point chain")
    require(raw_frames <= links | callers.keys(), "missing field frame source")
    point_children = [c for s in roots if s in point_chains | mixed for c in chain_children(plans[s], plans)]
    require(set(point_children) <= links | groups.keys() | sites | leaves.keys() | (raw_frames & callers.keys()), "missing point child adapter")
    roots = tuple(dict.fromkeys((*roots, *(c for c in point_children if c in callers or c in groups or c in sites))))
    scalar_chains = set(scalar_chains)
    require(not scalar_chains or (live and scalar_chains <= sources.keys()), "unknown scalar chain")
    if output is not None:
        output.schedule(plans, expand=groups.keys() | point_chains | mixed | scalar_chains | counted_callers,
                        leaves=leaves.keys() | scalar_leaves)
    nested = [c for s in roots if s in scalar_chains for c in chain_children(plans[s], plans)]
    require(set(nested) <= scalar_leaves | counted_callers, "missing scalar chain adapter")
    roots = tuple(dict.fromkeys((*roots, *nested, *sorted(snapshot_leaves))))
    binary = [c for s in roots if s in counted_callers for _, c in plans[s].calls]
    require(set(binary) <= scalar_leaves, "counted child requires a scalar leaf adapter")
    roots = tuple(dict.fromkeys((*roots, *(s for s in leaves if s in wanted), *binary)))
    # Reuse the frozen entry and BL modules. Only segBody and its consumers
    # have live versions, under fresh names in the same generated tree.
    chain_roots = (groups.keys() | point_chains | mixed) & set(roots)
    # Include read-only tests requested as roots without changing the frozen pilot.
    chain_starts = [c for s in roots if s in chain_roots for _, c in plans[s].calls
                    if c not in groups and c not in sites and (c not in leaves or c in links)]
    chain_starts.extend(s for s in roots if s in links and plans[s].calls and
                        not any(b.writable for b in plans[s].spec.buffers))
    for sym in dict.fromkeys(p.spec.symbol for child in chain_starts for p in descent(plans[child], plans)):
        add = partial(emit, owner=sym)
        p, rows, name = plans[sym], kernel.rows[sym], _camel_name(sym)
        raw, internal = sym in raw_frames, sym in callers
        require((sym in links or (raw and internal)) and live and
                all(w == 8 for w in widths[sym]), "invalid field chain")
        require(p.calls or sym in leaves, "missing live terminal field leaf")
        if p.calls:
            rec, parts = live_parts(p, plans, rows, starts[sym], raw=raw)
            for file, code in rec.items():
                add("CTKernel/Gen", file.removesuffix(".lean"), code)
            for stem, code in parts.items():
                add(standalone, stem, code)
            deck = "Indexed" + (families[sym] if families is not None else "") + "Deck"
            if not internal:
                add(standalone, name+"Placed", emit_placed_leaf(p, "Chain", deck=deck))
        add(standalone, name+"Chain", emit_field_chain(p, plans, rows, raw=raw, internal=internal))
    timed = counted_callers | {c for s in counted_callers if s in plans for _, c in plans[s].calls}
    for s in roots:
        add = partial(emit, owner=s)
        p, rows = plans[s], kernel.rows[s]
        deck = "Indexed" + (families[s] if families is not None else "") + "Deck"
        name = _camel_name(s)
        if s in groups:
            add(standalone, name+"GroupBody", emit_grouped_body(p, plans, groups[s]))
        if s in leaves:
            add(standalone, name+"Field", emit_field_leaf(p, leaves[s]))
        records = {}
        isolated = s in leaves and s in links
        rollout = live and (s not in links or isolated)
        fields = fields_for(p, rows, starts[s], records=records, segment_body=rollout, body_only=isolated)
        if rollout and len(p.blocks) == 1 and not p.calls and not p.spec.loops:
            leaf_widths = widths[s] if any(n != 8 for n in widths[s]) else ()
            require(not leaf_widths or s in scalar_leaves, "single leaf requires aligned X rows")
            framed = s in scalar_leaves and half_shape(p.spec)
            add(standalone, name+"Leaf", emit_leaf(p, rows, fields, isolated=isolated, pair_frame=framed,
                widths=leaf_widths, leaf_access=s in scalar_leaves and not p.depth))
            if s in leaves:
                add(standalone, name+"Internal", emit_internal_leaf(p, leaves[s], isolated=isolated))
                add(standalone, name+"Placed", emit_placed_leaf(p, deck=deck))
            if s in scalar_leaves:
                add(standalone, name+"Scalar", emit_scalar_leaf(p, rows, sources[s]))
                add(standalone, name+"Placed", emit_placed_leaf(p, "Scalar", deck=deck))
        elif s in scalar_leaves:
            raise ValueError(f"expected straight-line scalar leaf {s}")
        if s in groups or s in scalar_chains or s in point_chains or s in mixed:
            require(rollout and all(n == 8 for n in widths[s]), "chain requires live aligned X rows")
            chain = emit_chain(p, plans, rows, fields, variable_cost=groups.keys(),
                               point_sites=sites, field_sites=point_chains)
            for suffix, code in chain.items():
                add(standalone, name+suffix, code)
            law = any(c in point_chains for _, c in p.calls)
            add(standalone, name+"Epilogue", emit_epilogue(
                p, rows, fields, plans=plans, keep=s in point_chains | mixed, law=law))
            if s in groups:
                add(standalone, name+"Internal", emit_grouped_return(p, plans, groups[s]))
                if s in point_children:
                    add(standalone, name+"Chain", emit_grouped_chain(p, plans, groups[s]))
                add(standalone, name+"Placed", emit_placed_leaf(p, deck=deck))
            elif s in point_chains:
                add(standalone, name+"Point", emit_point_caller(p, plans, rows, sources[s], keep=True))
                add(standalone, name+"Placed", emit_placed_leaf(p, "Point", deck=deck))
            elif s in scalar_chains:
                add(standalone, name+"Scalar", emit_framed_scalar(p, plans, rows, sources[s]))
                add(standalone, name+"Placed", emit_placed_leaf(p, "Scalar", deck=deck))
        elif rollout and p.calls and not p.spec.loops and all(c in leaves for _, c in p.calls):
            require(all(n == 8 for n in widths[s]), "sequence requires aligned X rows")
            add(standalone, name+"Prologue", emit_prologue(p, rows, fields))
            add(standalone, name+"Sequence", emit_sequence(p, plans, rows, isolated_leaves=leaves.keys() & links))
            add(standalone, name+"Epilogue", emit_epilogue(p, rows, fields, keep=s in kept_moves))
            if s in callers:
                add(standalone, name+"Internal", emit_field_caller(p, callers[s], rows))
                add(standalone, name+"Placed", emit_placed_leaf(p, deck=deck))
            if s in moves:
                add(standalone, name+"Move", emit_point_move(p, sources[s], moves[s], keep=s in kept_moves))
                add(standalone, name+"Placed", emit_placed_leaf(p, "Move", deck=deck))
        elif s in callers or s in moves:
            raise ValueError(f"expected straight calls into registered leaves for {s}")
        elif rollout and p.calls and not p.spec.loops and _layout(p, rows)[2]:
            require(all(n == 8 for n in widths[s]), "restore requires aligned X rows")
            for suffix, code in split_initialization(p, rows, fields).items():
                add(standalone, name+suffix, code)
            add(standalone, name+"Restore", emit_epilogue(p, rows, fields, keep=True, restore_only=True))
        for file, code in records.items():
            if isolated:
                file = file.replace(name+"Record", name+"LiveRecord", 1)
            add("CTKernel/Gen", file.removesuffix(".lean"), code)
        reuse = s in pilot and bool(p.calls)
        add(standalone, name+"Calls", emit_calls(p, plans, rows, reuse_site=reuse))
        if live:
            add(standalone, name+"Observe", emit_observe(p))
        if p.calls or (s not in field and p.blocks):
            add(standalone, name+"Spills", emit_spills(p, rows, fields))
        # Pilot bindings already live in Bind{pc}. Do not emit a second module.
        if p.calls and not reuse:
            for pc, c in p.calls:
                child = plans[c]
                add(standalone, f"{name}Bind{pc}", emit_binding(
                    p.spec, child.spec, rows, pc, child.depth, caller_depth=p.depth, bundled=True))
        if p.calls:
            add(standalone, name+"Persistent", emit_persistence(p, plans, rows, fields))
        if s in copies or any(isinstance(loop.count, str) and ("/" in loop.count or "%" in loop.count)
                              for loop in p.spec.loops):
            add(standalone, name+"PublicCounts", emit_count_access(p, rows, optional=copies.get(s)))
        if s in counted_callers:
            require(len(p.calls) == 1, "expected a single counted child")
            _, c = p.calls[0]
            child = plans[c]
            require(not child.calls and not child.spec.loops and len(child.blocks) == 1 and
                    child.returns == (len(kernel.rows[c])-1,), "need a fixed-length leaf through RET")
            for suffix, text in emit_counted_caller(p, rows, fields, len(kernel.rows[c])).items():
                add(standalone, name+suffix, text)
            add(standalone, name+"Scalar", emit_counted_scalar(p, rows, sources[s]))
            add(standalone, name+"Placed", emit_placed_leaf(p, "Scalar", deck=deck))
        if s in timed:
            add(standalone, name+"Chain", emit_scalar_chain(p, plans, rows))
        if s in regions:
            require(rollout and p.spec.loops and not p.calls, "expected a serial loop region")
            source, returns, windows, bindings, grants, subcall = regions[s]
            module, theorem = sources[s]
            owner, sep, decl = theorem.rpartition(".")
            require(sep and decl == "contract", "expected a region contract")
            functional = program().function + ".CTKernel." + module
            namespace = program().function + ".CTKernel." + owner
            add(standalone, name+"Windows", render_windows(
                p, rows, fields, widths[s], functional, namespace, windows, bindings))
            if incoming and grants:
                for caller, parent in plans.items():
                    if any(c == s for _, c in parent.calls):
                        add(standalone, _camel_name(caller)+"To"+name+"Windows", render_grants(
                            parent, p, kernel.rows[caller], namespace, windows, grants, subcall=subcall), incoming=True)
            add(standalone, name+"Link", emit_region_link(
                p, source, functional, program().card+".Standalone."+name+"Windows", bindings, returns=returns))
            add(standalone, name+"PlacedRegion", emit_placed_region(p, namespace, deck=deck))
        if p.spec.loops:
            add("CTKernel/Gen", name+"RecordedRegion", emit_recorded_region(p, rows))
        if p.spec.loops or s in scoped:
            if rollout and s not in counted_callers:
                wrappers = emit_recorded_blocks(p, rows, starts[s], records)
                if s in scoped:
                    coverage = emit_store_coverage(p, rows, fields, widths[s], wrappers[name+"RecordedWindows.lean"])
                    add(standalone, name+"StoreCoverage", coverage)
                    add(standalone, name+"Scope", emit_region_scope(p, wrappers, coverage, deck=deck))
                    for suffix, code, site in emit_registered(p, rows, scoped[s], deck, plans, kernel.edges):
                        add(standalone, name+suffix, code, incoming=site)
                for file, code in wrappers.items():
                    add("CTKernel/Gen", file.removesuffix(".lean"), code)
        if p.spec.loops:
            heads = {loop.head for loop in p.spec.loops}
            # A lifted flow uses its scoped recorded block for the byte loop.
            # The independent byte-body adapter is only for post-index copies.
            if Flow not in scoped.get(s, {}) and any(r.tag == "ldrbPost" for b in p.blocks if b.start in heads
                   for r in rows[b.start:b.end]):
                body, indices = emit_byte_bodies(p, rows)
                require(all(f"{name}Record{i}.lean" in records for i in indices), "missing byte record")
                add(standalone, name+"ByteLoops", body)
            add(standalone, name+"NamedLoop", emit_named_loop(p, rows, shared_spills=bool(p.calls)))
        elif p.calls:
            add(standalone, name+"CallEdges", emit_call_edges(p, rows, shared_spills=True))
    return files
