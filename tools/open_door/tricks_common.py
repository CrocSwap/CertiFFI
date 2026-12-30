# SPDX-License-Identifier: Apache-2.0
"""What the trials (tricks*.py) need to put a question to judge.lean directly. `check` uses nothing of this."""
import argparse
import pathlib
import tempfile

from tools.open_door import check


def ask(command, folder, option, modules, *more):
    """The answer of judge.lean to one of its options for tests. `modules` are compiled in `folder`, and their sources stand there, too."""
    with tempfile.TemporaryDirectory() as place:
        check.for_judge(command, folder, modules, pathlib.Path(place))
        return check.run([*command, "--run"], folder, check.JUDGE, option, place, ",".join(modules), *more)


def judge(command, folder, name, address, words, widths, callees=(), *more, **options):
    """`check.judge`, but the Memory.lean of each function stands for its own description: what is compiled in `folder` is compared with itself. So a trial that is
    about something else needs no second copy of it."""
    with tempfile.TemporaryDirectory() as place:
        alone = {}
        for fn in (name, *(c for c, *_, proved in callees if proved)):
            if (folder / "OpenDoor" / fn / "Memory.olean").is_file():
                alone[fn, "Memory"] = pathlib.Path(place) / f"{fn}.text"
                check.as_text(command, folder, [f"OpenDoor.{fn}.Memory"], alone[fn, "Memory"])
        return check.judge(command, folder, name, address, words, widths, callees, *more, alone=alone, **options)


def last_line(asked, every, bad):
    """How a set of trials ends. If only some were asked for, the line says how many of how many, and never that all are as expected. `asked`: their names, or none for all."""
    if asked and set(asked) != set(every):
        return f"END OF A PART: asked {len(set(asked))} of {len(every)} trials, {bad} BAD"
    return "END: " + ("all as expected" if not bad else f"{bad} BAD")


def compile_there(command, folder, names):
    """Compile the finished files of these functions in `folder` itself, the called ones first. `check` leaves nothing there, and some trials change only one file of them."""
    for name in names:
        for file in check.sources(folder, name):
            check.compile_file(command, folder, file)


def main():
    parser = argparse.ArgumentParser(description="Compile a finished example in its own folder, as the trials want it. Only for files that you trust: nothing is sealed.")
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True, help="as for `check`, with {dir} for DIR")
    parser.add_argument("name", nargs="+", help="the functions, the called ones first")
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    compile_there(opts.lean.replace("{dir}", str(folder)).split(), folder, opts.name)


if __name__ == "__main__":
    main()
