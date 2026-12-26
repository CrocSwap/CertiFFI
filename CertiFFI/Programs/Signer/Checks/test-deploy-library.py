#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Exercise real release checks against a disposable, isolated test repository."""
from pathlib import Path
from hashlib import sha256
import json
import runpy
import shutil
import subprocess
import tempfile

reader = runpy.run_path(str(Path(__file__).with_name("deploy_library.py")))

def exercise(src, root):
    pkg = root / ".lake/packages/OSWitness"
    lib = pkg / "deploy"
    shutil.copytree(src, lib)
    t = root / "tools"
    t.mkdir()
    def git(*args):
        return subprocess.check_output(["git","-c","user.name=fixture","-c","user.email=test@localhost",
                                        *args], cwd=pkg, text=True).strip()
    git("init","-q")
    git("add","-f","deploy")
    git("commit","-qm","test fixture only")
    rev = git("rev-parse","HEAD")
    digest = sha256((lib / "lock.tsv").read_bytes()).hexdigest()
    git("tag","-a","v0.0","-m",f"TEST ONLY\nrev: {rev}\nosw_qual: PASS:fixture\nphasec_qual: PASS:fixture\ndeploy_lock_sha: {digest}")
    (root / "lake-manifest.json").write_text(json.dumps({"packages":[dict(name="OSWitness",url=str(pkg),rev=rev,inputRev=rev)]}))
    (root / "lakefile.toml").write_text(f'[[require]]\nname = "OSWitness"\ngit = "{pkg}"\nrev = "{rev}"\n')
    def write(name, header, *rows):
        p = t / (name + ".tsv")
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_text("\t".join(header.split())+"\n"+"".join("\t".join(r)+"\n" for r in rows))
    def lock():
        write("lock","kind path sha256",*[
            ["file",str(p.relative_to(root)),sha256(p.read_bytes()).hexdigest()]
            for p in t.rglob("*.tsv") if p.name != "lock.tsv"])
    write("deployment","program profile runtime instance constraint bridge guard", ["signer-v2","v1-signer","Runtime","instance","LAUNCHCFG","bridge","guard"])
    write("release","package tag rev",["OSWitness","v0.0",rev])
    h = "id kind constant statement owner evidence verdict level"
    write("premises", h)
    write("programs/toy/premises",h+" tie relation",["D-TOY","deployment-premise","-","test","test","-","pending","program","outside:osw:hosts/gb10/premises.tsv#D-SEALRES-OS","external"])
    write("program-gates","id kind generic grades instances row status tier satisfier")
    write("program-profiles","profile constraint note")
    write("deploy-params","profile constraint arg value")
    write("claims","theorem statement program premises note status witness unexercised wkind",
          ["T","S","toy","D-TOY","CC-TR-IRQPUBLIC","PROVED","W","-","joint"])
    write("ladder","claim image_sha model chip stamp audit note",["T","img","model","chip","t0","audit","-"])
    write("fidelity/stamps","id model chip image_sha replay_sha slices_sha coverage result signed date verdict",
          ["t0","model","chip","img","replay","slices","coverage","PASS","fixture","date","fixture"])
    base = "linux-gb10-elevated"
    ids = sorted(c for p,c,_ in reader["table"](lib / "profiles.tsv","profile constraint note") if p == base)
    req = reader["requirements_sha"](ids, [])
    write("claim-deploy","claim stamp profile extends osw_release lock_sha requirements_sha",
          ["T","t0","app",base,"v0.0",digest,req])
    def profile(b=base, tag="v0.0", sha=digest):
        write("deploy-programs","profile program extends osw_release lock_sha",["app","toy",b,tag,sha])
        lock()
    (t/"evidence/check").mkdir(parents=True)
    shutil.copy(Path(__file__).parent/"evidence/check/_common.py", t/"evidence/check")
    notes = reader["disclosures"](t,lib,[["T","t0","app"]],[("app",i,"") for i in ids])
    write("rulings","id by date scope note expires",reader["ruling"](notes))
    write("ladder","claim image_sha model chip stamp audit note",["T","img","model","chip","t0","audit",notes["T"]])
    def probe(name, error=None, op="bindings"):
        try:
            reader["projected_"+op if op in ("bindings","program_library","composite") else op](root)
        except ValueError as exc:
            if not error or error not in str(exc):
                raise
        else:
            if error:
                raise SystemExit(f"{name} accepted")
        print("PASS",name)
    profile()
    probe("current")
    probe("toy has no signer", "no program launcher binding", "program_library")
    paths = [t/"deploy-programs.tsv", t/"claim-deploy.tsv"]
    for path in paths:
        path.write_text(path.read_text().replace("\tapp\t","\tv1-signer\t").replace("\napp\t","\nv1-signer\t"))
    lock()
    probe("toy steals signer profile", "reserved profile", "program_library")
    for path in paths:
        path.write_text(path.read_text().replace("v1-signer","app"))
    lock()
    assert "SEALRES-OS" in notes["T"]
    note = (t/"ladder.tsv").read_text()
    (t/"ladder.tsv").write_text(note.replace("SEALRES-OS",""))
    lock()
    probe("missing external split host","stale D2522 disclosure")
    (t/"ladder.tsv").write_text(note)
    lock()
    profile("linux-gb10-base")
    probe("profile swap","profile or release changed")
    profile(tag="v0.1")
    probe("release drift","release or lock changed")
    profile(sha="0"*64)
    probe("lock drift","release or lock changed")
    profile()
    write("deploy-params","profile constraint arg value",["app","NOPERF","@phases","exit"])
    lock()
    probe("phase dropped","requirements or parameters changed")
    write("deploy-params","profile constraint arg value")
    lock()
    ladder, anchor = t / "ladder.tsv", t / "claim-deploy.tsv"
    oldl, olda = ladder.read_text(), anchor.read_text()
    ladder.write_text(oldl.replace("t0","fake"))
    anchor.write_text(olda.replace("t0","fake"))
    probe("paired unlocked edit","ladder.tsv lock mismatch")
    lock()
    probe("paired relocked edit","T0 evidence mismatch")
    ladder.write_text(oldl)
    anchor.write_text(olda)
    for path, name in ((ladder,"ladder"),(t/"claims.tsv","claim")):
        old = path.read_text()
        path.write_text(old + old.splitlines(True)[-1])
        lock()
        probe("duplicate "+name, "duplicate "+name)
        path.write_text(old)
    anchor.write_text(olda.splitlines(True)[0])
    lock()
    probe("missing anchor","missing deployment bindings")
    anchor.write_text(olda.replace("t0","fake"))
    lock()
    probe("stamp changed","T0 stamp changed")
    anchor.write_text(olda)
    lock()
    manifest = root / "lake-manifest.json"
    old = manifest.read_text()
    manifest.write_text(old.replace(rev,"0"*40))
    probe("wrong manifest","manifest pin")
    manifest.write_text(old)
    git("tag","-a","v0.1","-m",f"TEST ONLY\nrev: {rev}\nosw_qual: FAIL:fixture\nphasec_qual: PASS:fixture\ndeploy_lock_sha: {digest}")
    write("deployment","program profile runtime instance constraint bridge guard", ["signer-v2","v1-signer","Runtime","instance","LAUNCHCFG","bridge","guard"])
    write("release","package tag rev",["OSWitness","v0.1",rev])
    lock()
    probe("failed qualification","osw_qual")
    write("deployment","program profile runtime instance constraint bridge guard", ["signer-v2","v1-signer","Runtime","instance","LAUNCHCFG","bridge","guard"])
    write("release","package tag rev",["OSWitness","v0.0",rev])
    lock()
    # Doug D4616: the tag may be missing. The exact commit and the lock hash may not differ, with or without it.
    git("tag","-d","v0.0")
    probe("no tag yet")
    profile(sha="0"*64)
    probe("no tag, other lock hash","release or lock changed")
    profile()
    anchored = anchor.read_text()
    anchor.write_text(anchored.replace(digest,"0"*64))
    lock()
    probe("no tag, other lock hash in a claim row","profile or release changed")
    anchor.write_text(anchored)
    lock()
    for text in ("damaged\n",""):
        (pkg/".git/refs/tags/v0.0").write_text(text)
        probe("damaged tag file" if text else "empty tag file","cannot be read")
    (pkg/".git/refs/tags/v0.0").unlink()
    (pkg/".git").rename(root/"away")
    probe("package folder without a repository","cannot be read")
    (root/"away").rename(pkg/".git")
    probe("no tag, repository back")
    git("commit","-q","--allow-empty","-m","another commit, same files")
    probe("no tag, other commit checked out","package revision")
    other = git("rev-parse","HEAD")
    write("release","package tag rev",["OSWitness","v0.0",other])
    lock()
    probe("no tag, other commit in the release row","manifest pin")
    write("release","package tag rev",["OSWitness","v0.0",rev])
    lock()
    git("checkout","-q",rev)
    git("tag","-a","v0.0",other,"-m",f"TEST ONLY\nrev: {rev}\nosw_qual: PASS:fixture\nphasec_qual: PASS:fixture\ndeploy_lock_sha: {digest}")
    probe("tag on another commit","tag target")
    git("tag","-d","v0.0")
    git("tag","-a","v0.0","-m",f"TEST ONLY\nrev: {rev}\nosw_qual: PASS:fixture\nphasec_qual: PASS:fixture\ndeploy_lock_sha: {'0'*64}")
    probe("tag with another lock hash","tag deploy lock")
    git("tag","-d","v0.0")
    git("tag","v0.0")
    probe("tag without a message","git cat-file failed")
    git("tag","-d","v0.0")
    git("tag","-a","v0.0","-m",f"TEST ONLY\nrev: {rev}\nosw_qual: PASS:fixture\nphasec_qual: PASS:fixture\ndeploy_lock_sha: {digest}")
    probe("right tag again")
    (lib/"extra").touch()
    probe("untracked inventory","dirty or ignored")
    (lib/"extra").unlink()
    ignored = lib / "__pycache__"
    ignored.mkdir()
    (pkg / ".git/info/exclude").write_text("__pycache__/\n")
    (ignored / "cache.pyc").touch()
    probe("ignored package file","dirty or ignored")
    shutil.rmtree(ignored)
    (lib / "tools/registry.py").write_text("raise RuntimeError()\n")
    probe("modified script","dirty or ignored")

if __name__ == "__main__":
    import sys
    with tempfile.TemporaryDirectory() as d:
        exercise(Path(sys.argv[1]),Path(d))
