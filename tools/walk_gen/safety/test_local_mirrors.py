# SPDX-License-Identifier: Apache-2.0
"""Lake's Git materializer compares the resolved URL before checking the pin."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from .matrix import digest, local_mirrors


class LocalMirrors(unittest.TestCase):
    def test_exact_pinned_alias_only(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            mirror = root / "mirror"
            mirror.mkdir()
            pkg = root / ".lake/packages/Dep"
            (pkg / ".git").mkdir(parents=True)
            entry = dict(name="Dep", type="git", url="file:///original.git",
                         rev="b"*40, inputRev="b"*40, inherited=False)
            manifest = dict(version="1.3.0", packages=[entry])
            path = root / "lake-manifest.json"
            path.write_text(json.dumps(manifest))
            for raw, target, rev in [
                (entry["url"], str(mirror), "a"*40), ("file:///other", str(mirror), entry["rev"]),
                (entry["url"], entry["url"], entry["rev"]),
                (entry["url"], str(root/"missing"), entry["rev"])]:
                with patch("subprocess.check_output", side_effect=[raw, target, rev]):
                    self.assertEqual(local_mirrors(root, {}, root), ["lake"])
            report = {}
            with patch("subprocess.check_output", side_effect=[entry["url"], str(mirror), entry["rev"]]):
                args = local_mirrors(root, report, root)
            file = root / "mirrors.json"
            self.assertEqual(args, ["lake", "--packages="+str(file)])
            self.assertEqual(report["mirrors"], digest(file))
            self.assertEqual(json.loads(file.read_text()), dict(schemaVersion="1.3.0",
                             packages=[dict(entry, url=str(mirror))]))
            self.assertEqual(json.loads(path.read_text()), manifest)
