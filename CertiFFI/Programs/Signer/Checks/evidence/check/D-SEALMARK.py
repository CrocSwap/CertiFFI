"""R3 evidence check for premise D-SEALMARK, its static part (Doug D2311 L7, SealRetBeforeMarker; sve-c).

On the pinned image (facts sha), with sealCall = @facts:Signer.sealCallOff, sealRet = @facts:Signer.postSealRootOff,
cardCall = @facts:Signer.cardCallOff, marker = @facts:Signer.sealOff:
 (1) layout: sealRet = sealCall + 4 and marker = cardCall + 4; the instruction at sealCall is `bl v1_seal` and the one
     at cardCall is `bl secp256k1_ecdsa_sign` (the marker-writing bl: its return address is lb + marker);
 (2) [sealRet, cardCall) holds no branch, call, svc or eret: control reaches the marker-writing bl from sealRet only by
     falling through;
 (3) nothing enters (sealRet, cardCall] other than that fall-through, and nothing else makes the marker value:
     over the WHOLE image (every function, pre-seal code, handlers and the libc start path included; reviewer-2 C3),
     no direct branch or call targets [sealRet, marker], no adr or adrp+add forms an address in [sealRet, marker],
     and no R_AARCH64_RELATIVE addend (the only way a PIE data or literal-pool word holds an image address) lies in
     it. The interval includes the marker itself (reviewer-2 C1): only the bl at cardCall puts lb + marker in a
     register (x30). It includes sealRet itself (reviewer-2 LOW-1): only the bl at sealCall puts lb + sealRet in x30
     (implicitly, not as an operand), so sealPos is reached only by v1_seal's return. Address arithmetic beyond these forms is out of scope, as in closure_b's address-taken set;
 (4) v1_seal's sound indirect closure (closure_b --resolve-indirect --prune-noreturn) does not contain the function
     holding the marker-writing bl, so v1_seal cannot reach that bl before it returns.
Together: in every run, the marker-writing bl executes only after v1_seal has returned to sealRet
(SealRetBeforeMarker), so lb + marker is never a saved LR on the frame chain before sealPos.
usage: python3 -I tools/evidence/check/D-SEALMARK.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

c = Check("D-SEALMARK")
fx = facts(c)
img, sha = image(c, fx)
sealCall, sealRet = fx.hex("sealCallOff"), fx.hex("postSealRootOff")
cardCall, marker = fx.hex("cardCallOff"), fx.hex("sealOff")
ins, owner, fn = {}, {}, None
pages = {}
formed = []
for l in run("objdump", "-d", "--no-show-raw-insn", img).splitlines():
    m = re.match(r"^[0-9a-f]+ <(.+)>:$", l)
    if m: fn = m.group(1); pages = {}; continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", l)
    if not m: continue
    a, op, ar = int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()
    ins[a], owner[a] = (op, ar), fn
    t = re.match(r"^(x\d+), ([0-9a-f]+)", ar)
    if op in ("adr", "adrp") and t:
        v = int(t.group(2), 16)
        if op == "adr": formed.append((a, v))
        else: pages[t.group(1)] = v
    t = re.match(r"^x\d+, (x\d+), #0x([0-9a-f]+)$", ar)
    if op == "add" and t and t.group(1) in pages: formed.append((a, pages[t.group(1)] + int(t.group(2), 16)))
def at(a, want_op, want_sym):
    op, ar = ins.get(a, ("?", ""))
    if op != want_op or not re.search(r"<%s>$" % re.escape(want_sym), ar): c.fail("at %x: %s %s, expected %s <%s>" % (a, op, ar, want_op, want_sym))
at(sealCall, "bl", "v1_seal")
at(cardCall, "bl", "secp256k1_ecdsa_sign")
if owner[sealCall] != owner[cardCall]: c.fail("sealCall and cardCall in different functions")
if sealRet != sealCall + 4 or marker != cardCall + 4 or not sealRet <= cardCall:
    c.fail("layout: sealCall %x sealRet %x cardCall %x marker %x" % (sealCall, sealRet, cardCall, marker))
CTRL = re.compile(r"^(b|bl|blr|br|braa|brab|blraa|blrab|ret|reta\w*|b\.\w+|cbn?z|tbn?z|svc|eret\w*|hvc|smc|brk|udf)$")
mid = [a for a in range(sealRet, cardCall, 4)]
if any(a not in ins for a in mid): c.fail("window not fully decoded")
if [a for a in mid if CTRL.match(ins[a][0])]: c.fail("control transfer in [sealRet, cardCall)")
win = lambda v: sealRet <= v <= marker
into = [(a, op) for a, (op, ar) in ins.items() if re.match(r"^(b|bl|b\.\w+|cbn?z|tbn?z)$", op)
        and (lambda t: t and win(int(t.group(1), 16)))(re.search(r"\b([0-9a-f]+) <", ar))]
if into: c.fail("direct branches into the window: %r" % [(hex(a), owner[a], op) for a, op in into][:5])
if [a for a, v in formed if win(v)]: c.fail("adr/adrp+add forms a window or marker address at %r" % [(hex(a), owner[a]) for a, v in formed if win(v)][:5])
rel = re.findall(r"R_AARCH64_RELATIVE\s+([0-9a-f]+)", run("readelf", "-rW", img))
nrel = len(rel)
if [v for v in rel if win(int(v, 16))]: c.fail("RELATIVE addend into the window")
out = run("python3", "-I", os.path.join(EV, "s34b", "closure_b.py"), img, "v1_seal", "--resolve-indirect", "--prune-noreturn")
if not re.search(r"resolve-indirect=True$", out, re.M): c.fail("closure_b did not run with resolve-indirect")
heads = re.findall(r"^## root (\S+): (\d+) functions", out, re.M)
fns = set(re.findall(r"^  0x[0-9a-f]+\s+0x[0-9a-f]+ [0-9a-f]{64} (\S+) \|", out, re.M))
if [h for h, _ in heads] != ["v1_seal"] or not fns: c.fail("v1_seal closure: %r" % heads)
if owner[cardCall] in fns: c.fail("v1_seal's closure contains %s (the marker-writing bl)" % owner[cardCall])
c.result("sealClosure", heads[0][1]); c.result("window", "%d" % len(mid)); c.result("relative", nrel)
c.result("markerFn", owner[cardCall])
c.ok("image %s: bl v1_seal at sealCall, fall-through %d instructions to the marker-writing bl at cardCall; no branch, adr, "
     "adrp+add or RELATIVE addend anywhere in the image into [sealRet, marker]; v1_seal closure (%s functions) excludes %s"
     % (sha[:8], len(mid), heads[0][1], owner[cardCall]))
