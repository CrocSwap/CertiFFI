# SPDX-License-Identifier: Apache-2.0
"""NOT FULLY REVIEWED, see NOTE below. One run for a function that writes a struct: `matrix` hands over here.

The user's file is split by `write_struct`. Lean compiles three modules: Gen.Types (the struct line), Author (the user's text with empty
lines for the header) and Gen.Proof. `accept_write.lean` then checks two things by itself. `read-write` compares the user's file with the one that
Lean compiled, writes the header lines once more from the request, and reads the definitions with the rules of all other forms.
`accept-write` builds the whole statement from the request. The code in the request comes from the second ELF reader.
"""
from hashlib import sha256
import json
import re
from pathlib import Path

from . import elfwords, interrupted as interrupts, linked, request_text, step_limit, struct_text, typed_spec, write_struct
from .compose import Gap
from ..encodings import require

MODULES = ("Gen.Types", "Author", "Gen.Proof")
# The acceptance for this form is a file of its own (D4365). All other forms use accept.lean, and no line of it was changed for writes.
# Many definitions stand in both files, some with changes that only writes needs.
ACCEPT = Path(__file__).with_name("accept_write.lean")
_WRITES = re.compile(r"\([^()]*:\s*(?:rw|wo)Struct\b")
SECOND = ("A proof of your own (--pass 2) is not supported for functions that write a struct yet. Run it without --pass 2.")


def declared(text):
    """Does the certify line have a struct that the function writes?"""
    return any(_WRITES.search(m) for m in re.findall(r"(?ms)^[ \t]*certify\b.*?(?=\bmodels\b|\Z)", typed_spec._headers(text)))


def _digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(m, elf, source_file, text, attempt, out, ns, gen, result):
    """`m` is the module `matrix`: its helpers and its lock belong to the run."""
    result["abi"] = "structwrite"
    require(attempt == 1, SECOND)
    header = write_struct.header(text)
    symbol = header.symbol
    result.update(symbol=symbol, symbols=[symbol], layout=header.layout)
    seen, code = elfwords.read(elf, [symbol])
    require(seen == json.loads((out / "before.json").read_text())["elf"], "the program file changed")
    address, words = code[symbol]
    require(address >= m.LOWEST, m.low_address(symbol, address))
    result["addresses"] = {symbol: address}
    result["stage"] = "generate"
    try:
        function = linked.load_image(elf, [symbol])[symbol]
        files = write_struct.emit(function, text, ns)
        again = write_struct.emit(linked.load_image(elf, [symbol])[symbol], text, ns)
    except ValueError as reason:
        clear = write_struct.vector_advice(str(reason))
        if clear == str(reason):
            raise
        raise ValueError(clear) from reason
    require(files == again, "nondeterministic generation")
    request = json.loads(files["request.json"])
    # The generator's own reading of the program file is not used for the comparison.
    request["code"] = [address, list(words)]
    for module in MODULES:
        data = files[module.replace(".", "/") + ".lean"].encode()
        file = gen.joinpath(*module.split(".")).with_suffix(".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        with file.open("xb") as stream:
            stream.write(data)
        (out / (module + ".lean")).write_bytes(data)
        result["sources"][module] = m.digest(file)
    m.write_json(out / "request.json", request)
    result["stage"] = "toolchain"
    for tool in ("lake", "lean"):
        m.record_command(out, tool, [tool, "--version"], result)
    lake = m.local_mirrors(out, result)

    def build(module):
        result["stage"] = module
        m.record_command(out, module, [*lake, "build", ns + "." + module], result)

    def ask(key, *args):
        try:
            log = m.record_command(out, key, [*lake, "env", "lean", "-j1", "--run", str(ACCEPT), *args], result)
        except RuntimeError:
            m.decision((out / (key + ".log")).read_text(errors="replace"))
            raise
        return m.decision(log)

    build("Gen.Types")
    build("Author")
    result["stage"] = "author syntax"
    require(_digest(source_file) == _digest(out / "input.lean") == json.loads((out / "before.json").read_text())["author"],
            "your file changed during the run. Run it again and leave the file alone until the end")
    reading = ask("model", "read-write", str((out / "input.lean").resolve()), str((out / "Author.lean").resolve()), ns, header.layout,
                  json.dumps(request))
    result["author"], result["proofs"] = _digest(source_file), []
    result["shown"], result["unsure"] = reading["shown"], reading["unsure"]
    for part in result["shown"]:
        part.update(reading["header"])
    result["reordered"] = [(model, *order) for model, certify, names in zip(reading["models"], reading["certify"], reading["parameters"], strict=True)
                           if (order := m.reordered(certify.replace(" ", ""), names))]
    build("Gen.Proof")
    result["stage"] = "acceptance"
    accepted = ask("acceptance", "accept-write", ns, header.layout, json.dumps(request))
    require(accepted["certified"] == symbol and accepted["model"] == header.model, "unexpected certificate or model")
    require(set(accepted["changes"]) == {n for n, use in areas(request["header"]) if use == "update"}, "unexpected list of written areas")
    require(accepted["kept"] <= 18, "too few registers are kept")
    for key, what in (("limits", "a limit on instructions"), ("interrupted", "a result about interrupted calls")):
        require([x["symbol"] for x in accepted.get(key, ())] == [symbol], f"the tool did not look for {what}. Report this to the tool owner")
    result["interrupted"] = interrupted(accepted["interrupted"][0], function)
    if "mirrors" in result:
        require(m.digest(out / "mirrors.json") == result["mirrors"], "local mirror options changed")
    accepted.update(certificates=[dict(theorem=f"{header.layout}.{symbol}.certified", model=header.model)], claims=[symbol],
                    interface=[c.replace(" ", "") for c in reading["certify"]])
    result.update(stage="complete", status="pass", accepted=accepted, asked=request["header"])
    return None


def interrupted(answer, function):
    """What acceptance found, as `interrupted.report` gives it: the theorem, or the first instruction without a retry proof, or the reason."""
    if "why" not in answer:
        return dict(symbols=[answer["symbol"]], missing={})
    for i, row in enumerate(function.rows):
        # Named only if the table has no entry for the instruction at any alignment.
        if row.tag not in interrupts.LOOKUP:
            return dict(symbols=[], missing={answer["symbol"]: dict(function=answer["symbol"], word=i, instruction=f"{function.words[i]:#010x}, {row.tag}",
                                                                    reason=interrupts.no_entry(row, 16))})
    return dict(symbols=[], missing={answer["symbol"]: dict(function=answer["symbol"], reason="the tool did not find this theorem. This is a gap in "
                                                            "the tool, not a fault found in your function", lean=answer["why"])})


# The message. Words of the other forms where they fit; everything new here is a draft.

# The note on what only its author has tested. The last two sentences are true for the files that this reader saw.
PAGES = "of the arrays, tables and stack frame"      # The shared condition does not name structs.
PROVISIONAL = "provisional"      # The status in result.json; the exit code is 3.
NOTE = ("THIS IS NOT A PASS. If the tool's check works as intended, Lean has checked the proof, as it does for a pass. "
        "But this form, for functions that write a struct, is new, and its "
        "check is not fully reviewed. Until it is, the tool calls no result of this form a pass, and it ends with exit code 3, not 0. Three parts of "
        "the check have been examined only by their author: how it reads your author file, how it treats the generated types module and the "
        "request that the tool writes, and the part that runs the steps of the check one after the other. A fault there could make this result speak about another claim or another model than the ones in your file, "
        "or let a result through whose proof was not checked in full. "
        "So compare the claim and the model shown below with your author file. That finds some such faults, not all. One other reader has examined "
        "the claim and its rules in the library, and in the tool most of the parts that write the proof, and those that look for the example call "
        "and write this message. The rest of the tool's code for this form has been examined only in part.")

# The two sentences that a reader in a hurry missed in the first lines.
SOURCE = ("The tool did not read your source. The struct layout and the return type come from the author file and may be wrong. Compile the "
          "assertion lines at the end with your source: they check the layout, not the return type.")
NO_VALUE = " The certify line says `returns void`: this pass checked NO return value."
EXAMPLE = ("Lean has checked that at least one call meets all the conditions of the certificate. It has not checked that your calls meet them, "
           "nor that there are such calls for each case of your function.")


def areas(header):
    """Names and uses of all memory areas in the header of a request."""
    return [(a["name"], a["use"]) for a in header["structs"] + header["arrays"]]


def _struct(header):
    one, = header["structs"]
    fields = [dict(f, path=f["name"]) for f in one["fields"]]
    return one["name"], one["type"], dict(size=one["size"], align=one["align"], fields=fields), one["at"][1], one["null"]


def unchanged(report):
    """One warning for each written area without a call in which the model changes it."""
    return "".join(f"WARNING: The tool found no call in which `{report['accepted']['model']}` changes {name}. Perhaps there is one that it did "
                   f"not find. Check that your model really writes {name}: a model that never changes it may not be what was asked for."
                   + (" The condition behind `requires` can also exclude all calls in which something changes. Then a function that does nothing "
                      "would get this result, too." if report["asked"]["requires"] != ["true"] else "") + "\n"
                   for name, there in report["accepted"]["changes"].items() if not there)


def _multiple(kind):
    """An array is aligned by its elements, not by the struct."""
    size = int(kind[1:]) // 8
    return f", but its address must be a multiple of {size}" if size > 1 else ", but at any address"


def conditions(report):
    """What the caller owes for the struct and the array."""
    header = report["asked"]
    name, _, layout, reg, null = _struct(header)
    size, align = layout["size"], layout["align"]
    place = (f"the address of {size} byte{'s' * (size > 1)} that the program can read and write, of ordinary memory"
             + (f", a multiple of {align}" if align > 1 else "") + ", ending at or below 2^55. Each byte must be readable by the program at one "
             "address only, apart from tagged forms, and hold no page-table entries. ")
    out = [f"The caller must supply for {name} (x{reg}): " + (("0, or " + place + f"For {name} = 0 the model gets none, and nothing is written. ") if null
           else place + f"0 is not allowed: for {name} = 0 nothing is said. ") + "For an address that does not meet these conditions nothing is said."]
    for a in header["arrays"]:
        array, kind, pointer, length = a["name"], a["element"], a["at"][2], a["length"][2]
        out.append(f"{array} starts where {name}.{pointer} points and has {name}.{length} elements of type {kind}, both as they are "
                   f"at the call. The caller must supply this memory in the same way as {name}{_multiple(kind)}. The tool does not check that there is room for so many elements. "
                   f"If there is less, the function may read or write past the end, and this pass does not warn you. For calls in which {array} and "
                   f"{name} overlap nothing is said, unless {array} has no elements.")
    also = "".join(f", or the memory of {a['name']}," for a in header["arrays"])
    out.append(f"The pass does not know which memory is allocated. If {name}{also} was freed, but "
               "its bytes can still be read and written, the pass treats them as if they were still valid.")
    if header["requires"] != ["true"]:
        out.append("The condition behind `requires` in the certify line must hold at the call. If it does not, this pass says nothing: the "
                   "function may then also write outside its memory. What your model says for such calls was not checked, right or wrong. So "
                   "if the condition excludes a branch, nothing is said about your model in that branch. The tool does not check any caller.")
    return out


def no_other(m, report):
    """Without a result, "another result" would say that x0 is checked, too."""
    if report["asked"]["result"]:
        return m.NO_OTHER
    old = "It cannot return with another result, get stuck or run forever."
    require(m.NO_OTHER.count(old) == 1, "the text about other runs changed")
    return m.NO_OTHER.replace(old, f"It cannot leave anything else in {' or '.join(n for n, use in areas(report['asked']) if use == 'update')}, get stuck or run forever.")


def hints(report):
    header = report["asked"]
    name, struct, layout, _, _ = _struct(header)
    written = " and ".join(n for n, use in areas(header) if use == "update")
    text = (f"When a call that meets the conditions returns without an interruption, {written} hold{'s' * (' and ' not in written)} what the model says. The call itself changes no other byte that the program can "
            f"read, also not the bytes of {name} that are in no field. If a field of your type lies there, or behind the {layout['size']} byte{'s' * (layout['size'] > 1)} "
            "of the `struct` line, this pass does not say whether the function should have set it.\n"
            "The pass compares memory only at the return. It does not say in which order the function writes, or what the memory holds in between. "
            f"Another thread that reads {written.replace(' and ', ' or ')} during the call, for example without taking the lock, can see new and old values "
            "mixed. If the call is interrupted between two writes, this can last long.\n")
    kept = report["accepted"]["kept"]
    text += f"X{kept} to X30 and SP are as before the call. The other registers may hold anything{'' if not header['result'] else ', apart from the result'}.\n"
    if not header["result"] and kept:
        text += ("The certify line says `returns void`, so x0 and x1 were not checked. If your function returns something, for example an error code, "
                 "this pass says nothing about it.\n")
    if any(f["size"] == 8 for f in layout["fields"]) and not header["arrays"]:
        text += "Pointer fields are numbers here. Nothing is said about the memory that they point to.\n"
    # A model that was written for exchanged names stays wrong after the line is right.
    line = "Correct the `struct` line and run the tool again."
    about = struct_text._layout({struct: layout}, False)
    require(about.count(line) == 1, "the text about the layout changed")
    return text + about.replace(line, "Correct the `struct` line, and the model if it uses the exchanged names, and run the tool again.") + "".join(struct_text._number(b) for b in sorted({n["bits"] for n in header["numbers"]}))


# All fields of a `struct` line look the same, so the name decides. A field of the source with such a name is then not checked: the message says it.
_PAD = re.compile(r"_?pad(ding)?_?\d*")


def assertions(report):
    """The lines that check the layout. The user's type has no member for padding, so a line about it would not compile."""
    _, struct, layout, _, _ = _struct(report["asked"])
    names = [f["name"] for f in layout["fields"]]
    pads = [n for n in names if _PAD.fullmatch(n)]
    if len(pads) == len(names): pads = []
    text = struct_text.assertions(dict(abi="struct", structs=dict(layouts={struct: dict(layout, fields=[f for f in layout["fields"] if f["name"] not in pads])})))
    if pads:
        text += (f"The lines say nothing about {', '.join(pads)}: the tool takes a field with this name for padding, which your type does not declare. The lines check "
                 "the size of the struct and all other fields. If your type does declare a field with this name, check its place and size yourself.\n")
    return text


# The texts that the forms share say "this pass". Only the tool's own lines go through here, never the author's text.
_CALLED = (("this pass does not warn you", "this message does not warn you"), ("before you rely on this pass", "before you rely on this result"), ("this pass checks", "this check covers"),
           ("This pass checks", "This check covers"), ("this pass checked", "this check covered"), ("this pass has not checked", "this check has not covered"),
           ("this pass", "this check"), ("This pass", "This check"), ("The pass ", "The check "), ("the pass ", "the check "))
_UNSHOWN = 'Read it in result.json under "shown" before you rely on this pass.\n'


def not_a_pass(text):
    for old, new in _CALLED:
        text = text.replace(old, new)
    return text


def passed(m, report):
    """The message of a result that Lean and acceptance have checked, in the order of `matrix.passed`. It is no pass, see NOTE."""
    theorem = report["accepted"]["certificates"][0]["theorem"]
    warning = "".join(f"WARNING: the header passes {', '.join(ours)} in this order, but {model} names its parameters in the order "
                      f"{', '.join(theirs)}. Arguments go by position, not by name. Check that this is what you mean.\n"
                      for model, ours, theirs in report.get("reordered", ()))
    warning += "".join(f"WARNING: {why}.\n" for why in report["unsure"]) + unchanged(report) + m.shown_warnings(report["shown"])
    bullets = "".join(f"- {b}\n" for b in (*conditions(report), *(x.replace(PAGES, "of the arrays, structs, tables and stack frame") for x in m.BULLETS)))
    # The claim and the model stand high: only there does a reader see exchanged names.
    author = f"{m.asked_block(report)}{m.shown(report['shown'], m.asked_line(report))}".replace(_UNSHOWN, not_a_pass(_UNSHOWN))
    return (f"PROVISIONAL  {theorem}\n{NOTE}\n" + not_a_pass(f"{m.uninterrupted(report)}{warning}") + author + not_a_pass(
            f"{SOURCE}{NO_VALUE if not report['asked']['result'] else ''}\n{m.PLACES}\n{m.narrow(report).replace('`returns x0`', '`returns U64 @ x0`')}") +
            # Paths of the user stand in this part: only its first words change.
            m.files(report).replace("This pass is about", "This check is about", 1) + not_a_pass(
            ("" if not report["asked"]["result"] else m.DEPENDS + "\n") +
            f"{hints(report)}{m.pointers(report)}{step_limit.lines(report)}{m.TIME}\n"
            "WHAT IS PROVED: for every call that meets the conditions, there is a run without interruption to the return address in X30 with the "
            f"memory{' and the result' if report['asked']['result'] else ''} of the model. {no_other(m, report)}\n{EXAMPLE}\n{m.interrupted_runs(report)}"
            f"{m.UNCHECKED}\n{bullets}") + assertions(report)).rstrip("\n")


def summary(m, report):
    status, stage = report["status"], report["stage"]
    if status in ("pass", PROVISIONAL):
        return passed(m, report)
    if status == "command_failed" and stage == "Author":
        return "Author check failed. See " + report.get("author_errors", "Author.log") + ("\n" + report["first_error"] if report.get("first_error") else "")
    if status == "command_failed" and stage == "Gen.Proof" and (report.get("generated_timeout") or not report.get("generated_error", True)):
        # No error of Lean about a goal: this decides nothing, so no word about the model.
        return ("Lean did not finish the proof. Most likely it ran out of memory, time or steps. This does not show that your function or your model is "
                "wrong, and not that they are right. You can try a model that is written closer to the code, or code from another optimization level or "
                "compiler. A result is then about that new file. If neither helps, report Gen.Proof.log to the tool owner, also if it is empty. A proof of "
                "your own is not supported for this form yet.")
    if status == "command_failed" and stage == "Gen.Proof":
        return ("Lean could not prove that the program does what the model says. This alone does not show that the model is wrong. Check the model, the struct "
                "line, the certify line and the program first. Then search for `unsolved goals` in Gen.Proof.log, near its end, and look at the equation in the next line that begins with `⊢`. If it is true for all values, the model is right there, but "
                "the tool's proof did not get that far. Then write the model closer to the code, with the same widths: compilers often calculate a byte in 32 bits. "
                "A proof of your own is not supported for this form yet.")
    if status == "command_failed" and stage == "Gen.Types":
        return "Tool limit or tool fault in Gen.Types. Report Gen.Types.log to the tool owner."
    if stage == "author syntax" and status == "invalid":
        return "The author file may contain only def, abbrev, theorem, namespace, section, open, comments, one layout line and one certify line.\n" + report["reason"]
    prefix = "The tool cannot work with this input. It stopped" if status == "gap" else "Check failed"
    return f"{prefix} at {stage}. {report.get('reason', '')}"
