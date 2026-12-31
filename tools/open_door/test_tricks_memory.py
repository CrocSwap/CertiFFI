"""The steps of `tricks_memory --prepare` take the file that they mean, in whatever order the disk lists a folder."""
import argparse
import pathlib
import tempfile
import unittest
from unittest import mock

from . import tricks_memory


class Prepare(unittest.TestCase):
    def test_the_file_with_the_memory_line_is_named(self):
        """testdata/jump_at_end has five of them. A disk that lists box_first.mem first must not change the step."""
        glob, seen = pathlib.Path.glob, {}

        def box_first(self, pattern, **more):
            return iter(sorted(glob(self, pattern, **more), key=lambda p: (p.name != "box_first.mem", p.name)))

        for step, pair in tricks_memory.PAIRS.items():
            with (tempfile.TemporaryDirectory() as tmp, mock.patch.object(pathlib.Path, "glob", box_first), mock.patch.object(tricks_memory, "tool") as tool,
                  mock.patch.object(tricks_memory.subprocess, "run") as run, mock.patch.object(tricks_memory.shutil, "copy"), mock.patch.object(tricks_memory, "whole", return_value=0)):
                self.assertEqual(0, tricks_memory.described_pair(argparse.Namespace(dir=pathlib.Path(tmp)), f"{step}.elf", *pair))
            calls = [[str(x) for x in c.args] for c in tool.call_args_list if c.args[0] == "memory"] + [[str(x) for x in c.args[0]] for c in run.call_args_list]
            files = {pathlib.Path(c[c.index("--memory") + 1]) for c in calls}
            self.assertEqual((3, 1), (len(calls), len(files)))
            (seen[step],) = files
            self.assertTrue(seen[step].is_file(), seen[step])
        self.assertEqual({"pair": "count.mem", "jump": "count.mem", "jump_row": "row.mem"}, {step: f.name for step, f in seen.items()})


if __name__ == "__main__":
    unittest.main()
