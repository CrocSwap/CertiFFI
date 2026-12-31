# SPDX-License-Identifier: Apache-2.0
"""What `check` says about linked memory (`Memory.ShapeCertified`). judge.lean gives the numbers of the description ("shape" in its answer), here they become words.

Nothing is decided here. A key or a form that is not known raises an error, so nothing of a description stays unsaid.
"""


def plural(n, one, more=None):
    return f"{n} {one if n == 1 else more or one + 's'}"


def ranges(pairs):
    """[[1, 64], [128, 128]] as "1 to 64 and 128"."""
    return " and ".join(str(a) if a == b else f"{a} to {b}" for a, b in pairs)


def limit(valid, size):
    """The numbers that a field may hold, or "" if all of its size may stand there."""
    top = 2 ** (8 * size) - 1
    if not valid or any(a == 0 and b >= top for a, b in valid):
        return ""
    if len(valid) == 1 and valid[0][1] >= top:
        return f"{valid[0][0]} or more"
    return f"only {ranges(valid)}"


def only(d, keys, what):
    if set(d) != set(keys):
        raise ValueError(f"shapes.py does not know this form of {what}: {sorted(d)}")
    return [d[k] for k in keys]


def target(kind, anchor, tag):
    place = f"a node of kind {kind}"
    if anchor:
        place = f"byte {anchor} of {place}"
    if tag:
        return f"to {place}, or to none. Its low {plural(tag, 'bit')} {'is' if tag == 1 else 'are'} data, not address"
    return f"to {place}, or NULL"


def links(items):
    out = []
    for l in items:
        at, kind, anchor, tag = only(l, ["at", "target", "anchor", "tag"], "a link")
        out.append(f"A link at {at}: {target(kind, anchor, tag)}.")
    return out


def fields(items):
    """Data fields: those that may hold every number in one sentence, each other one with its numbers."""
    free, bound = [], []
    for f in items:
        at, size, count, valid = only(f, ["at", "size", "count", "valid"], "a field")
        if count == 0:
            continue
        name = f"{plural(size, 'byte')} at {at}" if count == 1 else f"{count} numbers of {plural(size, 'byte')} from {at} on"
        l = limit(valid, size)
        if l:
            bound.append(f"{name}, {'' if count == 1 else 'each '}{l}")
        else:
            free.append(name)
    return [f"Data: {', '.join(free + bound)}."] if free or bound else []


def bytes_of(items, more=()):
    spans = [(f["at"], f["at"] + f["size"] * f["count"]) for f in items if f["count"]] + list(more)
    return sorted(spans)


def gaps(spans, size):
    """The bytes from 0 to `size` in none of the spans."""
    out, at = [], 0
    for a, b in sorted(spans) + [(size, size)]:
        if at < a:
            out.append((at, min(a, size)))
        at = max(at, b)
    return [(a, b) for a, b in out if a < b]


def span(a, b):
    return f"byte {a}" if b == a + 1 else f"bytes {a} to {b - 1}"


def kind_lines(i, k):
    size, align, data, lk, tail = only(k, ["size", "align", "fields", "links", "tail"], "a kind of nodes")
    if tail is None:
        head = f"  kind {i}: {plural(size, 'byte')}, aligned to {align}."
        out = [" ".join([head] + links(lk) + fields(data))]
        rest = gaps(bytes_of(data, [(l["at"], l["at"] + 8) for l in lk]), size)
        if rest:
            out.append(f"          Nothing is said about {' and '.join(span(a, b) for a, b in rest)}.")
        return out
    at, wide, one, count, rf, rl = only(tail, ["at", "size", "align", "count", "fields", "links"], "the records of a kind")
    # Without a record the node still has `size` bytes; its records may begin before that, in the padding at the end of the struct.
    head = f"  kind {i}: at least {plural(size, 'byte')}, aligned to {align}."
    own = []
    lens = []
    if count is None:
        own.append("How many records follow stands in no field. The result holds for every number of them that the condition allows.")
    else:
        c_at, c_size, valid = only(count, ["at", "size", "valid"], "the number of records")
        l = limit(valid, c_size)
        own.append(f"{'An' if c_size == 8 else 'A'} {c_size}-byte number at {c_at} says how many records follow{f'; it is {l}' if l.endswith('or more') else f', {l}' if l else ''}.")
        lens = [(c_at, c_at + c_size)]
    out = [" ".join([head] + own + links(lk) + fields(data))]
    out.append(" ".join([f"          Records of {plural(wide, 'byte')} from byte {at} on, each aligned to {one}"
                         + ("." if not (rf or rl) else "; in each:")] + links(rl) + fields(rf)))
    if at < size:
        out.append(f"          Each node must be readable for at least {size} bytes, also if its records end before.")
    rest = gaps(bytes_of(data, [(l["at"], l["at"] + 8) for l in lk] + lens), min(at, size))
    if rest:
        out.append(f"          Nothing is said about {' and '.join(span(a, b) for a, b in rest)}.")
    rest = gaps(bytes_of(rf, [(l["at"], l["at"] + 8) for l in rl]), wide)
    if rest:
        out.append(f"          Nothing is said about {' and '.join(span(a, b) for a, b in rest)} of a record.")
    return out


def pointer(p, firsts):
    p = {k: v for k, v in p.items() if k not in ("target", "anchor", "tag")}
    (form, at), = p.items()
    if form == "first":
        return firsts[at]["place"], None
    if form not in ("fixed", "record"):
        raise ValueError(f"shapes.py does not know a pointer of the form {form}")
    return form, at


def site(p, shape):
    form, at = pointer(p, shape["firsts"])
    if at is None:
        return form
    kind, i = at
    if form == "fixed":
        return f"the link at {shape['kinds'][kind]['links'][i]['at']} of kind {kind}"
    return f"the link at {shape['kinds'][kind]['tail']['links'][i]['at']} of a record of kind {kind}"


def two_ways(shape):
    """Each pair once: the description names both orders."""
    seen, out = [], []
    for a, b in shape["two_ways"]:
        if [b, a] in seen:
            continue
        seen.append([a, b])
        tagged = a["tag"] or b["tag"]
        out.append(f"If {site(a, shape)} and {site(b, shape)} hold the same address{' (without their data bits)' if tagged else ''}, they read it in two different ways. "
                   "The result may not cover such a call.")
    return out


def lines(shape, allowed=None):
    """The text about linked memory, line by line. `allowed`: the author's condition as text, None if it is `True`."""
    kinds, firsts, pairs, cases, shifts, node, size_of = only(shape, ["kinds", "firsts", "two_ways", "cases", "shifts", "node", "size_of"], "a description of linked memory")
    every = [l for k in kinds for l in k["links"] + (k["tail"]["links"] if k["tail"] else [])] + firsts
    tags, anchors, records = any(l["tag"] for l in every), any(l["anchor"] for l in every), any(k["tail"] for k in kinds)
    begins = "the address that is named above" if anchors else "the address where its node begins"
    out = [f"LINKED MEMORY, {plural(len(kinds), 'kind')} of nodes. A node is a struct that others may point to; its kind says what stands where in it. A link is a pointer to a node."
           + (" Records are equal pieces that follow each other in a node, like the entries of an array." if records else ""),
           "The result holds for every number of nodes, and for every way to link them that the condition below allows. Whether a call with an empty list or a NULL first pointer "
           "is covered stands only in that condition. `check` doesn't say it."]
    for i, k in enumerate(kinds):
        out += kind_lines(i, k)
    for f in firsts:
        place, kind, anchor, tag = only(f, ["place", "target", "anchor", "tag"], "a first pointer")
        what = f"byte {anchor} of a node of kind {kind}" if anchor else f"a node of kind {kind}"
        out.append(f"  {place} holds the address of {what}, or {'of none' if tag else 'NULL'}." + (f" Its low {plural(tag, 'bit')} {'is' if tag == 1 else 'are'} data, not address." if tag else ""))
    if node is not None:
        r, kind, anchor = only(node, ["register", "target", "anchor"], "the returned node")
        out.append(f"  At the end x{r} holds the address of {f'byte {anchor} of ' if anchor else ''}a node of kind {kind}, or NULL. Which one stands in the model.")
    if tags:
        out.append("In a link with data bits, the address is what remains when these bits are set to 0. It is 0, and then the link leads to no node, or exactly "
                   f"{begins}. So a link that leads to no node can still be a number other than 0.")
        if any(not l["tag"] for l in every):
            out.append(f"Every other link is NULL or holds exactly {begins}.")
    else:
        out.append(f"Every link is NULL or holds exactly {begins}.")
    out.append("All nodes can be read. They may share bytes with each other. The function changes none of them.")
    if any(limit(f["valid"], f["size"]) for k in kinds for f in k["fields"] + (k["tail"]["fields"] if k["tail"] else []) if f["count"]) or \
            any(k["tail"] and k["tail"]["count"] and limit(k["tail"]["count"]["valid"], k["tail"]["count"]["size"]) for k in kinds):
        out.append("A call in which one of these numbers has another value is not covered. The numbers have no sign.")
    out += two_ways(shape)
    for s in shifts:
        place, more, multiple = only(s, ["place", "more", "multiple"], "a shift")
        out.append(f"The description needs an address that is {more} more than a multiple of {multiple} in {place}. A call without that is not covered.")
    for c in cases:
        r, low, bits, valid = only(c, ["register", "low", "bits", "valid"], "an open answer")
        part = f"x{r}" if (low, bits) == (0, 64) else f"the low {bits} bits of x{r}" if low == 0 else f"bits {low} to {low + bits - 1} of x{r}"
        out.append(f"What the function leaves in {part} is not compared with the model: only that it is one of {ranges(valid)}.")
    out.append("CONDITION ON THE NODES, as the author wrote it (check has not judged it):" if allowed else "CONDITION ON THE NODES: none.")
    if allowed:
        out += ["  " + l for l in allowed.splitlines()]
    if size_of:
        out.append("ATTENTION: This condition uses `sizeOf`. In Lean that is not a number of bytes: it also adds up the numbers that stand in the nodes. "
                   "So a limit on it can leave out a call only because a large number stands in its memory. Count nodes and records with `length`. If `sizeOf` stands there only as the measure by which Lean sees that a recursion ends, `sizeOf` itself leaves out nothing.")
    many = any(k["tail"] and (k["tail"]["count"] is None or not k["tail"]["count"]["valid"] or any(b >= 2 for _, b in k["tail"]["count"]["valid"])) for k in kinds)
    out.append("The proof has at least one example call that meets the condition: with at least two nodes, a node of each kind, no first pointer NULL"
               + (", and two records in a node of each kind that can have two" if many else "") + ". It can be a special one.")
    out.append("Nothing is said about a call in which a link leads somewhere else, a length is wrong, or links form a ring that the condition excludes.")
    return out
