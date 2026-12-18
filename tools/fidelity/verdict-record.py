#!/usr/bin/env python3
"""tools/fidelity/verdict-record.py (reviewer-2 LOW-2, boss D2481): vendor a bus verdict for a fidelity stamp.

Run it where the bus store is (the bus's documented read interface: $AGENTBUS_HOME/mail/<agent>/{new,cur,sent}/
<id>.md). It finds every copy of message <id>, requires the sender's own sent copy among them and every copy
byte-identical, writes that file to OUT/<id>.md, and prints the tools/fidelity/verdicts.tsv row
(id, sha256, from, checked_by, date). --stamp ID refuses a verdict its sender has since followed with a later SIGNED VERDICT naming
that stamp (reviewer-2 LOW-A); other later mentions are listed. With --compare FILE it compares an existing vendored copy instead of writing.
Copy OUT/<id>.md to tools/fidelity/verdicts/ and append the row; C-fidelity then checks the copy against the row.
stdlib only; reads the bus store, never writes it."""
import argparse, datetime, glob, hashlib, os, re, sys

ap = argparse.ArgumentParser()
ap.add_argument("--bus-var", required=True, help="the bus state dir ($AGENTBUS_HOME, the dir holding mail/)")
ap.add_argument("--id", required=True)
ap.add_argument("--checker", required=True, help="your bus id")
ap.add_argument("--stamp", required=True, help="the stamp id the verdict is for: refused if its sender sent a later message naming it")
g = ap.add_mutually_exclusive_group(required=True)
g.add_argument("--out", help="dir to write <id>.md into")
g.add_argument("--compare", help="an existing vendored copy to compare byte for byte")
a = ap.parse_args()
if not re.fullmatch(r"\d{8}T\d{6}\.\d{6}Z-[0-9a-f]{4}", a.id):
    sys.exit(f"not a bus message id: {a.id}")
copies = sorted(glob.glob(os.path.join(a.bus_var, "mail", "*", "*", a.id + ".md")))
if not copies:
    sys.exit(f"no copy of {a.id} under {a.bus_var}/mail")
blobs = {c: open(c, "rb").read() for c in copies}
first = blobs[copies[0]]
bad = [c for c, b in blobs.items() if b != first]
if bad:
    sys.exit(f"copies of {a.id} differ: {bad}")
head = first.decode("utf-8").partition("\n\n")[0]
hdr = dict(l.split(": ", 1) for l in head.splitlines() if ": " in l)
frm = hdr.get("from", "")
if hdr.get("id") != a.id or not frm:
    sys.exit(f"{a.id}: header id/from wrong: {hdr}")
if os.path.join(a.bus_var, "mail", frm, "sent", a.id + ".md") not in [os.path.normpath(c) for c in copies] and \
        not os.path.isfile(os.path.join(a.bus_var, "mail", frm, "sent", a.id + ".md")):
    sys.exit(f"{a.id}: no sent copy in the sender {frm}'s mailbox")
# reviewer-2 LOW-A: 'cite the latest' must hold at adoption time, not only among vendored verdicts: refuse if the
# sender has since sent a later message that names the stamp (it may narrow or withdraw it)
if a.stamp:
    if not re.search(rf"(?<![\w-]){re.escape(a.stamp)}(?![\w-])", first.decode("utf-8").partition("\n\n")[2]):
        sys.exit(f"{a.id} does not name the stamp {a.stamp}")
    # a later message from the sender that names the stamp and says SIGNED VERDICT (the signer's marker for a
    # verdict) supersedes this one, even if it names this id (it may say 'supersedes <id>'); every other later
    # mention (a pointer such as 'verdict is now <id>', a review plan) is listed for the adopter to read
    later, notes = [], []
    for f in sorted(glob.glob(os.path.join(a.bus_var, "mail", frm, "sent", "*.md"))):
        mid = os.path.basename(f)[:-3]
        if mid <= a.id:
            continue
        txt = open(f, encoding="utf-8", errors="replace").read()
        if not re.search(rf"(?<![\w-]){re.escape(a.stamp)}(?![\w-])", txt):
            continue
        if re.search(r"SIGNED VERDICT", txt, re.I):
            later.append(mid)
        else:
            notes.append(mid)
    if later:
        sys.exit(f"{frm} sent later SIGNED VERDICT(s) naming {a.stamp}: {later}; vendor the latest instead")
    for mid in notes:
        print(f"# note: later message {mid} from {frm} mentions {a.stamp} (not a superseding verdict): read it",
              file=sys.stderr)
if a.compare:
    if open(a.compare, "rb").read() != first:
        sys.exit(f"{a.compare} DIFFERS from the bus copies of {a.id}")
else:
    os.makedirs(a.out, exist_ok=True)
    open(os.path.join(a.out, a.id + ".md"), "wb").write(first)
sha = hashlib.sha256(first).hexdigest()
print(f"{a.id}\t{sha}\t{frm}\t{a.checker}\t{datetime.date.today().isoformat()}")
print(f"# {len(copies)} identical bus copies, sender's sent copy present", file=sys.stderr)
