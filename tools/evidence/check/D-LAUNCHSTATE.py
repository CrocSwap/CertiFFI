"""R3 evidence check for premise D-LAUNCHSTATE (boss 16:43Z: the sha check; the row is otherwise class A).

The row's evidence column (tools/premises.tsv) cites rta-trustv/<NAME>.md (sha256 <p>...) + addendum (<q>...)
+ addendum2 (<r>...). Each file, rta-trustv resolved as ~/fleet/rw/rta-trustv (the path convention of
tools/images.tsv) (<NAME>.addendum.md, <NAME>.addendum2.md for the addenda), must exist, and its sha256 must
start with the cited prefix. The full sha256 of each is a result row, so a change to any file FAILs C-evidence
even where the row's prefix still matches.
NOT re-checked: what the records say (kernel source lines, /proc measurements, strace lines).
usage: python3 -I tools/evidence/check/D-LAUNCHSTATE.py [REPO_ROOT]"""
import hashlib, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, ROOT

c = Check("D-LAUNCHSTATE")
fx = facts(c)
img, _ = image(c, fx)
rows = [l.split("\t") for l in open(os.path.join(ROOT, "tools", "premises.tsv"), encoding="utf-8").read().splitlines()]
row = [r for r in rows if r[0] == "D-LAUNCHSTATE"]
if len(row) != 1 or len(row[0]) < 6: c.fail("no single D-LAUNCHSTATE row")
ev = row[0][5]
m = re.search(r"rta-trustv/([\w.-]+)\.md \(sha256 ([0-9a-f]{8,})\.\.\.\) \+ addendum \(([0-9a-f]{8,})\.\.\.\) "
              r"\+ addendum2 \(([0-9a-f]{8,})\.\.\.\)", ev)
if not m: c.fail("evidence column does not cite the record and its two addenda in the expected form")
# rta-trustv/ is the fleet's ~/fleet/rw/rta-trustv (the convention of the paths in tools/images.tsv); it does not
# depend on where the image itself is read from (test copies move the image)
base = os.path.expanduser(os.path.join("~", "fleet", "rw", "rta-trustv"))
for suffix, pre in (("", m.group(2)), (".addendum", m.group(3)), (".addendum2", m.group(4))):
    f = os.path.join(base, m.group(1) + suffix + ".md")
    try:
        h = hashlib.sha256(open(f, "rb").read()).hexdigest()
    except OSError as e:
        c.fail("%s: %s" % (f, e.strerror))
    if not h.startswith(pre): c.fail("%s sha256 %s, the row cites %s..." % (os.path.basename(f), h[:16], pre))
    c.result("sha" + (suffix.lstrip(".") or "record"), h)
c.ok("the launch-state record and both addenda match the row's sha256 prefixes (full shas pinned)")
