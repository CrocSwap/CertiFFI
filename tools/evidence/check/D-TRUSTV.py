#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R3 evidence check for premise D-TRUSTV (boss D2448 R3 P6): conjunct coverage. D-TRUSTV has no measurement of its
own: it is the conjunction whose evidence column names, conjunct by conjunct, the premise rows that carry each
atom (D-TRUSTV's evidence is D-TRUSTVL's for conjuncts (1)-(3), so the cited rows are D-TRUSTVL's, a superset). This check takes every premise id cited in D-TRUSTVL's statement and evidence (a prose wildcard
'D-R1-*' expands to every D-R1- row) and requires each to be a premises.tsv row (or a listed retired one) that is CHECKED: in
tools/evidence/check/required.txt (C-evidence), or cited by a constraint the v1-signer deploy profile requires (the
deploy gate), or a named model or firmware premise; any other must be on _common.TRUST_OPEN with the R3 piece that closes
it. A covered OPEN entry, or one no longer cited, prints INFO. Prints the coverage table.
NOT re-checked: that the row's conjunct-to-row mapping is complete (the Lean TrustV/TrustVL definition against
the prose); the rows' own evidence beyond their checks.
usage: python3 -I tools/evidence/check/D-TRUSTV.py [REPO_ROOT]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, trust_refs, trust_cover, trust_inputs

c = Check("D-TRUSTV")
root = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else ".")
rows, req, gated = trust_inputs(root)
for r in ("D-TRUSTV", "D-TRUSTVL"):   # reviewer-2 LOW-3 on 4326d5a6
    if r not in rows: c.fail("no premises.tsv row %s" % r)
# D-TRUSTV's evidence is 'Identical to D-TRUSTVL's evidence for conjuncts (1)-(3)': it must keep saying so
if "Identical to D-TRUSTVL's evidence" not in rows["D-TRUSTV"][5]: c.fail("D-TRUSTV no longer defers to D-TRUSTVL's evidence")
refs = trust_refs(rows["D-TRUSTVL"][3] + " " + rows["D-TRUSTVL"][5], ("D-TRUSTV", "D-TRUSTVL"), rows)
bad, info, table = trust_cover(refs, {k: v[1] for k, v in rows.items()}, req, gated)
for i in info: print("INFO " + i)
for i, cls in table: print("COVER\t%s\t%s" % (i, cls))
if bad: c.fail("; ".join(bad))
n = {k: sum(1 for _, x in table if x.split(":")[0].split(" ")[0] == k) for k in ("C-evidence", "deploy-gate", "OPEN")}
c.result("conjuncts", "%d cited rows: %d C-evidence, %d deploy-gate, %d OPEN, %d model/firmware/retired" % (
    len(table), n["C-evidence"], n["deploy-gate"], n["OPEN"], len(table) - sum(n.values())))
c.ok("every conjunct row of D-TRUSTVL is checked, named model/firmware, or OPEN with its piece")
