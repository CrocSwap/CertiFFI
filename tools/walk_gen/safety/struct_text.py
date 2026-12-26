# SPDX-License-Identifier: Apache-2.0
"""What the messages say about a function that reads structs through pointers.

Nothing here enters a proof. The numbers come from the certify line and the layout, which acceptance compares with the
certificate. Only `unread` looks at the generated module.
"""
from pathlib import Path
import re
import struct

from . import linked, typed_spec
from .compose import Gap

# Claim.ReadsBlocks: every load of the run lies in `areas`. It says nothing about fetches and page tables.
LOADS = ("In the run that this pass describes, the function loads data only from inside the structs that the certify line "
         "declares. This is about its load instructions, not about how the processor reads the code and the page tables.")
# The claim fixes the memory at the end: atState ... (memory s) t. `memory` is what the program can read.
UNCHANGED = "The call itself leaves every byte that the program can read as it was. "
CONDITIONS = ("eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv")

C_MACROS = """#define CF_INT(e) _Generic((e), _Bool: 1, char: 1, signed char: 1, unsigned char: 1, short: 1, unsigned short: 1, \\
  int: 1, unsigned: 1, long: 1, unsigned long: 1, long long: 1, unsigned long long: 1, default: 0)
/* CF_PTR(e) is 1 if e is a pointer. The `struct` line writes a pointer as U64, so an 8-byte field may be one.
   An array is none, although C lets you write p[0] for both. */
#define CF_PTR(e) (__builtin_classify_type(e) == 5 && \\
  __builtin_types_compatible_p(__typeof__(e), __typeof__(1 ? (e) : (e))))"""
RUST_WIDTH = "const fn width<T, F>(_: fn(&T) -> &F) -> usize { size_of::<F>() }"
RUST_ELEMENT = "const fn element<T, E, const N: usize>(_: fn(&T) -> &[E; N]) -> usize { size_of::<E>() }"


# Names of the fields, for the proof of pass 1.

def places(abi):
    """Where a field stands in the contents, and how the author writes it."""
    return [(f"{p.name}{'.2' * m}.1" + "[0]" * (f.count == 1), f"{p.struct.name}.{f.name} {p.name}")
            for p in abi.structs for m, f in enumerate(p.struct.fields)]


def projections(abi):
    return list(dict.fromkeys(f"{p.struct.name}.{f.name}" for p in abi.structs for f in p.struct.fields))


# The entry in the result file.

def function(text):
    """The function as the certify line names it. A refused header has no interface."""
    m = re.search(r"(?m)^[ \t]*certify\s+([\w.]+)", typed_spec._headers(text))
    return m[1] if m else "the function"


def record(name, abi):
    """The interface as plain data. `summary` only gets the report."""
    return dict(symbol=name, result=abi.result, bits=abi.result_bits,
                pointers=[dict(name=p.name, struct=p.struct.name, reg=p.reg, null=p.null) for p in abi.structs],
                numbers=[dict(name=n.name, reg=n.reg, bits=n.bits) for n in abi.numbers],
                layouts={p.struct.name: dict(size=p.struct.size, align=p.struct.align, fields=[
                    dict(name=f.name, path=f.path, type=f.type, offset=f.offset, size=f.size, count=f.count)
                    for f in p.struct.fields]) for p in abi.structs})


_READ = re.compile(r"given(\d+)\.holds((?:\.2)*)\.1 \d+ \(by decide\)")


def unread(abi, image):
    """The fields that no path loads. Each load in the generated proof names its field."""
    met = {(int(k), at.count("2")) for k, at in _READ.findall(image)}
    return [f"{p.name}.{f.name}" for k, p in enumerate(abi.structs) for m, f in enumerate(p.struct.fields)
            if (k, m) not in met]


# Refusals.

def mnemonic(row):
    """The instruction as a disassembler names it."""
    if row.tag == "condBranch":
        return "b." + CONDITIONS[row.fields[0] & 15 if len(row.fields) == 1 else row.fields[-1] & 15]
    name = re.sub(r"(?:Imm|Shift|Extend|Reg|Post|Pre|U)$", "", row.tag)
    if row.fields and row.fields[-1] == 31:
        name = {"subs": "cmp", "adds": "cmn", "ands": "tst"}.get(name, name)
    return name


def _compare(rows, word):
    """The comparison that a branch or a select reads, if it stands before it in the same straight piece."""
    if rows[word].tag not in ("condBranch", "csel", "csinc", "csinv", "csneg"):
        return word
    for i in range(word - 1, -1, -1):
        if re.match(r"(?:subs|adds|ands|bics|adcs|sbcs|ccm[pn])", rows[i].tag):
            return i
        if rows[i].flow != "next":
            break
    return word


def _sentence(text):
    return text if text.endswith((".", ">", "]")) else text + "."


def refusal(exc, stage, elf, name):
    """The message for a header or an instruction that is not supported with structs. None: the usual message."""
    head = f"Refused: {name}\n"
    if isinstance(exc, Gap):
        if exc.phase != "struct":
            return None
        try:
            symbol = name.split(".")[-1]
            fn = linked.load_image(elf, [symbol])[symbol]
        except (OSError, ValueError):
            return None
        word = _compare(fn.rows, exc.word) if "compares the addresses" in exc.reason else exc.word
        return f"{head}{fn.pc + 4 * word:#x} {mnemonic(fn.rows[word])}: {_sentence(exc.reason)}"
    if stage == "declaration":
        return head + _sentence(str(exc))
    if stage == "generate" and (found := re.search(r"walker form at \S+ (0x[0-9a-f]{8})$", str(exc))):
        # The three address forms of LDPSW.
        if int(found[1], 16) & 0xFE400000 == 0x68400000:
            return (f"{head}{exc}. This instruction (ldpsw) loads two signed 32-bit values and extends them to 64 bits. "
                    "It is not supported yet.")
    return None


def _bytes(f):
    last = f["offset"] + f["size"] * f["count"] - 1
    return str(last) if last == f["offset"] else f"{f['offset']}-{last}"


def shown_bytes(abi, goal):
    """The places of the fields that an open goal names, such as `kind 0, len 4-7`. Lean prints `t.len` or `Token.len t`."""
    r = record("", abi)
    owners = {s: "|".join(re.escape(n) for n in (s, *(p["name"] for p in r["pointers"] if p["struct"] == s)))
              for s in r["layouts"]}
    found = [(s, f) for s, layout in r["layouts"].items() for f in layout["fields"]
             if re.search(rf"(?<![\w.])(?:{owners[s]})\.{re.escape(f['name'])}(?![\w'])", goal)]
    several = len({s for s, _ in found}) > 1
    return ", ".join(f"{s + '.' if several else ''}{f['name']} {_bytes(f)}" for s, f in found)


def null_goals(abi, detail, goals):
    """Which open goals are about a call with NULL. Lean marks them `case none`; the goal itself can be just `False`.

    The mark comes from the first step of the proof, `rcases r with _ | r`. A model can have an Option of its own. So the
    goal must also not list `r`: for a pointer that is not NULL, Lean lists it. Only with one argument that may be NULL:
    with several the order of the marks is not fixed here. And only if the log has the goals that the message shows.
    Else nothing, because a wrong name is worse than none."""
    null = [p["name"] for p in record("", abi)["pointers"] if p["null"]]
    lines = detail.splitlines()
    tops = [i for i, line in enumerate(lines) if line.startswith("⊢ ")]
    if len(null) != 1 or len(tops) != sum(line.startswith("⊢ ") for line in goals.splitlines()):
        return ""
    def about_null(i):
        top = i
        while top > 0 and not lines[top].startswith("case ") and lines[top-1].strip() and "unsolved goals" not in lines[top-1]:
            top -= 1
        listed = {n.rstrip("✝") for line in lines[top+1:i] if " : " in line for n in line.split(" : ")[0].split()}
        return lines[top] == "case none" and null[0] not in listed
    found = [k for k, i in enumerate(tops, 1) if about_null(i)]
    if not found:
        return ""
    what = "This goal is about a call" if len(tops) == 1 else (
        f"Goal {found[0]} is about a call" if len(found) == 1 else
        f"Goals {', '.join(map(str, found[:-1]))} and {found[-1]} are about calls")
    return f"{what} with {null[0]} = 0 (NULL). There the model gets `none` for {null[0]}."


def goal_bytes(report):
    found = report.get("structs", {}).get("bytes")
    return f"\nBytes: {found}." if found else ""


# A pass.

def _listed(names, last):
    return names[0] if len(names) == 1 else ", ".join(names[:-1]) + f" {last} " + names[-1]


def _pointer(p, layout, alone):
    size, align = layout["size"], layout["align"]
    place = (f"the address of {size} readable byte{'s' * (size > 1)} of ordinary memory, " +
             (f"a multiple of {align}, " if align > 1 else "") + "ending at or below 2^55. " +
             (f"All {size} bytes, also those that the function does not read. " if size > 1 else ""))
    name = p["name"]
    text = f"The caller must supply for {name} (x{p['reg']}): "
    if not p["null"]:
        return text + place + (f"0 is not allowed: for {name} = 0 nothing is said, and the code may crash. For any other "
                               "address nothing is said.")
    return (text + "0, or " + place + "For any other address nothing is said. " +
            ("For 0 the model gets none, and nothing is read through the pointer." if alone else
             f"For {name} = 0 the model gets none for {name}, and nothing is read through {name}."))


def _gaps(layout):
    found, at = [], 0
    for start, stop in [*((f["offset"], f["offset"] + f["size"] * f["count"]) for f in layout["fields"]),
                        (layout["size"], layout["size"])]:
        if at < start:
            found.append(str(at) if start == at + 1 else f"{at}-{start - 1}")
        at = stop
    return found


# Rust promises no order of the fields without repr(C) (D4157). The sentence stands once: in the WARNING, or else beside the
# assertion lines for Rust, because the tool does not know the language of the source.
ORDER = ("ithout #[repr(C)] rustc may put the fields in another order than your source, and may change it with the next "
         "build.")
RUSTC = (f"WARNING: The ELF file names the compiler rustc. If your source is Rust: w{ORDER} Then this pass can be about a "
         "layout that your type does not have. Compile the assertion lines at the end of this message with your source "
         "before you use this pass. If you add #[repr(C)], build again and run the tool on the new file.\n")


def names_rustc(elf):
    """Does .comment name rustc? A stripped file has no such section, and a library can bring the name into a C program."""
    try:
        data = Path(elf).read_bytes()
        sections, _ = linked._tables(data)
        names = sections[struct.unpack_from("<H", data, 62)[0]]
        for name, kind, _, _, off, size, *_ in sections:
            if kind == 1 and data.startswith(b".comment\0", names[4] + name):
                return b"rustc version" in data[off:off + size]
    except (OSError, ValueError, IndexError, struct.error):
        pass
    return False


def _layout(layouts, rustc):
    """One line for each struct, and what the assertion lines at the end of the message are for."""
    text = "Layout used, from the `struct` line in your author file, not from your source. The numbers are bytes:\n"
    for name, layout in layouts.items():
        gaps = _gaps(layout)
        text += (f"  {name}, size {layout['size']}, alignment {layout['align']}: " +
                 ", ".join(f"{f['name']} {_bytes(f)}" for f in layout["fields"]) + "." +
                 (f" In no field: {', '.join(gaps)}." if gaps else "") + "\n")
    if any(_gaps(layout) for layout in layouts.values()):
        text += ("A byte is in no field if the `struct` line names no field for it. If a byte is in no field of any struct of the "
                 "call, its value does not change the part of the result that this pass checks.\n")
    text += RUSTC * rustc
    quoted = any(f["path"] != f["name"] for layout in layouts.values() for f in layout["fields"])
    typedefs = " ".join(f"If {name} has no typedef in C, put `typedef struct {name} {name};` above the lines."
                        for name in layouts)
    return text + (
        "The tool does not compare this layout with your C or Rust type. The tool alone can miss a wrong size, a wrong type of a "
        "field or exchanged names. It only refuses machine code that contradicts the `struct` line, for example code that loads "
        "bytes that are in no field.\n"
        "So compile the assertion lines at the end of this message with your source. They compare the size and alignment of "
        "the struct, and the place and size of each field in the `struct` line. So they also find exchanged names of fields"
        f"{', except where a field has its source name in quotes' * quoted}. They do not find a wrong sign or a field that you left out, "
        "nor in Rust a field that is not an integer. For a float or an array the certificate speaks about the raw bits. "
        "They also do not look at the parameters of your function. Compare them with the certify line yourself: each "
        "parameter must point to the struct that the certify line names for its register. The tool does not "
        "notice another struct with the same layout. "
        "A successful compile says nothing about an ELF file that was built from another source or with other flags. If you "
        "change the source or build again, run the tool again on the new file.\n"
        "If an assertion about a size, an offset or the alignment fails, the certificate is about another layout. Correct "
        "the `struct` line and run the tool again. In C, if only "
        "`field types` fails, a field is not an integer in your source, such as a `double`. The certificate then speaks "
        "about its raw bits. If a name is unknown, replace it by the name that "
        f"your source gives to the same field. If your source has bit fields there, see \"Bit fields\" in docs/MATRIX.md. {typedefs}\n")


def c_lines(layouts):
    text = [C_MACROS]
    for name, layout in layouts.items():
        types, sizes = [], [f"sizeof({name}) == {layout['size']}", f"_Alignof({name}) >= {layout['align']}"]
        for f in layout["fields"]:
            place = f"(({name} *)0)->{f['path']}"
            one = place + "[0]" * (f["count"] > 1)
            types.append(f"(CF_INT({one}) || CF_PTR({one}))" if f["size"] == 8 else f"CF_INT({one})")
            sizes += [f"offsetof({name}, {f['path']}) == {f['offset']}", f"sizeof({place}) == {f['size'] * f['count']}"]
            if f["count"] > 1:
                sizes += [f"sizeof({one}) == {f['size']}", f"!CF_PTR({place})"]
        for parts, label in ((types, f"{name}: field types"), (sizes, name)):
            text.append(f"_Static_assert({_wrapped(parts)}, \"{label}\");")
    return "\n".join(text)


# Names that a C field can have and that Rust only takes with `r#` in front.
RUST_KEYWORDS = frozenset("abstract as async await become box dyn final fn gen impl in let loop macro match mod move mut "
                          "override priv pub ref trait try type unsafe unsized use virtual where yield".split())


def _rust_path(path):
    return re.sub(r"\w+", lambda m: "r#" + m[0] if m[0] in RUST_KEYWORDS else m[0], path)


def rust_lines(layouts):
    arrays = any(f["count"] > 1 for layout in layouts.values() for f in layout["fields"])
    text = [RUST_WIDTH, *([RUST_ELEMENT] if arrays else [])]
    for name, layout in layouts.items():
        sizes = [f"size_of::<{name}>() == {layout['size']}", f"align_of::<{name}>() >= {layout['align']}"]
        for f in layout["fields"]:
            path = _rust_path(f["path"])
            sizes += [f"offset_of!({name}, {path}) == {f['offset']}",
                      f"width(|t: &{name}| &t.{path}) == {f['size'] * f['count']}"]
            if f["count"] > 1:
                sizes.append(f"element(|t: &{name}| &t.{path}) == {f['size']}")
        text.append(f"const _: () = assert!({_wrapped(sizes)});")
    return "\n".join(text)


def _wrapped(parts):
    """`a && b && …` in lines that fit a terminal."""
    lines = [parts[0]]
    for part in parts[1:]:
        if len(lines[-1]) + len(part) > 100:
            lines.append("  && " + part)
        else:
            lines[-1] += " && " + part
    return "\n".join(lines)


def conditions(report):
    """What the caller owes for the pointers, for the list of conditions."""
    s = report["structs"]
    pointers, layouts = s["pointers"], s["layouts"]
    found = [_pointer(p, layouts[p["struct"]], len(pointers) == 1) for p in pointers]
    if len(pointers) > 1:
        found.append(f"{_listed([p['name'] for p in pointers], 'and')} may be the same struct or overlap.")
    return found


def _number(bits):
    """Claim.arg: the low bits of the register, without a sign."""
    part = ("is its whole register" if bits == 64 else
            f"is the low {bits} bits of its register. The other bits of the register may hold anything")
    return (f"A number argument of {bits} bits {part}. An `int{bits}_t` fits, too. The model says whether these bits are read as "
            "signed or unsigned.\n")


def fixed(bullets):
    """The conditions that every pass has, without the halves about writing: the claim has no written area and no frame."""
    out = []
    for b in bullets:
        b = b.replace("the arrays, tables and stack frame that", "the structs that")
        b = re.sub(r"(does not contain the return address\.) What the function may write.*", r"\1", b)
        out.append(re.sub(r"(when the function is entered), and those that it may write must already be writable\.", r"\1.", b))
    return out


def hints(report):
    """Behind the claim: the layout that the pass uses, and what the reader may take for more than it is. Or ""."""
    if report["abi"] != "struct":
        return ""
    s, layouts = report["structs"], report["structs"]["layouts"]
    text = LOADS + "\n" + _layout(layouts, report["structs"].get("rustc", False))
    if any(f["size"] == 8 for layout in layouts.values() for f in layout["fields"]):
        text += "Pointer fields are numbers here. Nothing is said about the memory that they point to.\n"
    text += "".join(_number(bits) for bits in sorted({n["bits"] for n in s["numbers"]}))
    return text + (f"A register has no sign. If the caller reads x{s['result']} as signed, compare the model with the signed "
                   "value.\n")


def notes(report):
    """For NOTES: what `unread` found. It is a search in the text of the generated proof, and no theorem states it."""
    s = report.get("structs", {})
    if not s.get("unread"):
        return []
    if len(s["pointers"]) == 1:
        return [f"NOTE  In the generated proof no load reads {_listed(s['unread'], 'or')}. The certificate itself says only that "
                "all loads stay inside the struct."]
    # Two pointers may be equal or overlap: then a load through one reads the bytes of the other struct too.
    fields = {}
    for name in s["unread"]:
        pointer, field = name.split(".", 1)
        fields.setdefault(pointer, []).append(field)
    parts = [f"no load through {p} reads the field{'s' * (len(f) > 1)} {_listed(f, 'or')}" for p, f in fields.items()]
    return [f"NOTE  In the generated proof {_listed(parts, 'and')}. If two of the structs are the same or overlap, a load "
            "through another pointer can still read these bytes. The certificate itself says only that all loads stay inside "
            "the structs."]


def assertions(report):
    """The lines that compare the layout with the source, at the end of the message. Or ""."""
    if report["abi"] != "struct":
        return ""
    layouts = report["structs"]["layouts"]
    order = "" if report["structs"].get("rustc") else f" W{ORDER}"
    return ("ASSERTION LINES. Paste them below the type in your source, and compile with the same compiler and flags. If C and "
            "Rust code share the type, compile both sets. The Rust type needs "
            f"#[repr(C)].{order}\nC, with <stddef.h>:\n" + _indent(c_lines(layouts)) +
            "Rust, with std::mem::{align_of, offset_of, size_of}:\n" + _indent(rust_lines(layouts)))


def _indent(text):
    return "".join(f"    {line}\n" for line in text.split("\n"))
