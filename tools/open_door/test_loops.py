# SPDX-License-Identifier: Apache-2.0
"""`cuts` and `join` on small programs of our own: from the machine words through listing, cuts, paths and memory to the goals. No Lean."""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tools.open_door import cuts, join
from tools.open_door.test_open_door import program

ROOT = Path(__file__).resolve().parents[2]
WORDS = {
    "nested": """b40003a1 aa0003e5 d2800000 8b010ca6 d503201f f94000a1 b4000222 d2800003 14000004 91000463 eb03005f 54000180 f240003f 8b010424 d341fc21
        9a840421 eb03003f 54ffff01 910020a5 ca030000 eb0600bf 54fffe01 d65f03c0 aa0103e3 910020a5 ca030000 eb0600bf 54fffd41 17fffffa d2800000
        d65f03c0""",
    "states": """b4000621 d2884805 aa0003e2 8b010004 52800006 52800003 d2800000 f2a001e5 14000010 7100803f 54000160 7100b43f 540003c0 5100c023 7100247f
        54000248 8b000800 8b000460 eb05001f 5400038c 52800023 91000442 eb04005f 54000200 39400041 34fffe03 7100047f 54fffe40 5100c021 7100243f
        54fffee9 92800040 d65f03c0 7100b83f 54000161 91000442 52800043 eb04005f 54fffe41 710000df da800400 d65f03c0 52800026 2a0603e3 17ffffe9
        92800020 d65f03c0 92800000 d65f03c0 d2800000 d65f03c0""",
    "joins": """aa0003e2 aa0103e0 b9400041 34000061 b9400441 8b214000 b9400841 34000081 b9400c41 2a0103e1 ca010000 b9401041 34000081 b9401441 2a0103e1
        9b017c00 b9401841 34000061 b9401c41 cb214000 b9402041 34000081 b9402441 0b010421 8b010000 b9402841 34000081 b9402c41 531b6821 ca010000
        b9403041 34000081 b9403441 32000021 9b017c00 b9403841 34000081 b9403c41 53027c21 cb010000 b9404041 34000061 b9404441 8b214000 b9404841
        34000081 b9404c41 2a0103e1 ca010000 b9405041 34000081 b9405441 2a0103e1 9b017c00 b9405841 34000061 b9405c41 cb214000 d65f03c0""",
    "inc": """91000400 d65f03c0""",
    "gap": """d503201f d503201f""",
    "bump": """b4000381 a9bd7bfd 910003fd a90153f3 aa0003f4 a9025bf5 aa0103f5 52800056 d2800013 14000006 97fffff2 f8337a80 91000673 eb1302bf 54000100
        f8737a80 b5ffff40 d2800020 a94153f3 a9425bf5 a8c37bfd d65f03c0 710006df 54000060 52800036 17ffffef d2800000 17fffff7 d2800000 d65f03c0""",
}      # inc, gap, bump stay in this order: bump calls inc by its distance.
SAYS = {
    "nested": "memory (d : roArray U64 @ x0 length n) (n : U64 @ x1) (w : U64 @ x2) returns U64 @ x0",
    "states": "memory (d : roArray U8 @ x0 length n) (n : U64 @ x1) returns U64 @ x0",
    "joins": "memory (f : roArray U32 @ x0 length 24) (x : U64 @ x1) returns U64 @ x0",
    "inc": "memory (x : U64 @ x0) returns U64 @ x0",
    "bump": "memory (d : rwArray U64 @ x0 length n) (n : U64 @ x1) returns U64 @ x0 stack 48 calls inc"}
CUTS = {"nested": (5, 12), "states": (21, 24), "joins": (20, 40), "inc": (), "bump": (15,)}      # what `cuts` proposes
HAND = {**CUTS, "states": (18, 24), "bump": (8, 15, 18)}      # chosen by hand, for the tests of `join`
SIZES = {"bump": [2, 1, 4, 1], "nested": [2, 3, 5], "states": [2, 3, 15], "joins": [16] * 3}      # ways from each cut, calls followed


def tool(name, *more):
    return subprocess.run([sys.executable, "-B", "-m", "tools.open_door." + name, *map(str, more)], cwd=ROOT, capture_output=True, text=True)


def write(name, out, line):
    """listing, paths and memory for one function, with these cuts; bump first needs the files of inc."""
    if name == "bump":
        write("inc", out, [])
    same = ("--elf", place / "own.elf", "--function", name, "--out", out, *(("--callee", "inc") if name == "bump" else ()))
    for command, more in (("listing", ()), ("paths", line), ("memory", (*line, "--memory", place / (name + ".mem")))):
        run = tool(command, *same, *more)
        if run.returncode:
            raise AssertionError(f"{name}, {command}: {run.stdout[-500:]}{run.stderr[-500:]}")


def setUpModule():
    global place
    folder = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(folder.cleanup)
    place = Path(folder.name)
    (place / "own.elf").write_bytes(program({n: [int(x, 16) for x in w.split()] for n, w in WORDS.items()}))
    for name, says in SAYS.items():
        (place / (name + ".mem")).write_text(says + "\n")
    for name in SIZES:
        write(name, place, [x for n in HAND[name] for x in ("--cut", n)])


def real(name):
    return json.loads((place / "OpenDoor" / (name + ".json")).read_text())


def memory(name):
    return place / "OpenDoor" / name / "Memory.lean"


def sample(n):
    rows = [dict(index=i,op='nop',reads=[],writes=[],reads_flags=False,
                 writes_flags=False,data=None,next=[i+1]) for i in range(n)]
    rows[-1].update(op='ret',next=[])
    return dict(schema=2,instructions=rows,calls=[],gaps=[])

def diamonds():
    d = sample(12)
    for i in range(0,10,2):
        d['instructions'][i].update(op='cbz',next=[i+2,i+1])
    return d

def enumerate_paths(d,chosen,expand):
    # Independently enumerate actual words from the JSON, with a bound
    # before expansion so a missed cycle never hangs the tests.
    rows = d['instructions']
    calls = {c['index']:c['tail'] for c in d['calls']}
    auto = {0,*calls,*(i+1 for i,tail in calls.items() if not tail)}
    assert not chosen & auto
    stops = chosen | ({0} if expand else auto)
    answer = {}
    for start in stops if expand else stops-calls.keys():
        stack = [(start,())]
        count = 0
        while stack:
            i,prefix = stack.pop()
            if (prefix and i in stops) or rows[i]['op']=='ret' or calls.get(i):
                count+=1
                assert count<=16,(start,'too many paths')
                continue
            assert i not in prefix,(start,i,'cycle')
            targets = [i+1] if i in calls else set(rows[i]['next'])
            stack.extend((t,prefix+(i,)) for t in targets)
        answer[start]=count
    return answer

def chain(k,ways):
    g=join.Graph.__new__(join.Graph)
    g.params='m0 a0'
    g.where=''
    g.reg={}
    g.edges={}
    g.cuts=['0']
    for i in range(k):
        n,c=str(2*i),str(2*i+1)
        g.reg[n]=g.reg[c]={'x0':'BitVec 64'}
        g.edges[n]=[join.Edge(f'way{i}_{j}',n,[('when0',f'x0 = {j}#64')],c,['m','x0'],'','') for j in range(ways)]
        g.edges[c]=[join.Edge('call'+c,c,[],str(2*i+2),['m','x0'],'OpenDoor.help','')]
    e=str(2*k)
    g.reg[e]={'x0':'BitVec 64'}
    g.edges[e]=[join.Edge('way999',e,[('result','r = x0')],'',[],'','')]
    return g

class Cuts(unittest.TestCase):
    def compare(self,d):
        g = cuts.Listing(d)
        extra = g.propose()
        self.assertEqual(extra,g.propose())
        for expand in (False,True):
            self.assertEqual(enumerate_paths(d,extra,expand),g.counts(extra,expand))
        return extra

    def test_address_writeback(self):
        d=sample(7)
        r=d['instructions']
        r[1].update(op='adrp',writes=['x8'])
        r[2].update(op='ldrPost',reads=['x8'],writes=['x8','x9'],data=dict(base='x8',base_moves_by=8))
        r[4].update(op='ldrU',reads=['x8'],writes=['x9'],data=dict(base='x8',base_moves_by=0))
        g=cuts.Listing(d)
        self.assertRaisesRegex(ValueError,'live address',g.validate,{3})
        g.validate({5})

    def test_implicit_flags(self):
        d=real('bump')
        d['instructions'][11]['reads_flags']=True
        self.assertRaisesRegex(ValueError,'implicit cut 11: live flags',cuts.Listing,d)

    def test_way_limit(self):
        d=diamonds()
        self.assertTrue(self.compare(d))
        self.assertRaisesRegex(ValueError,'more than 16',cuts.Listing(d).validate,set())

    def test_unsafe_join(self):
        d=diamonds()
        for i,r in enumerate(d['instructions']):
            if i%2==0 and 0<i<10: r.update(op='movk',writes=['x9'],reads=['x9'])
            else: r.update(writes=['x9'])
        self.assertTrue(self.compare(d).isdisjoint({2,4,6,8}))

    def test_no_solution(self):
        d=diamonds()
        d['instructions'][0]['writes_flags']=True
        d['instructions'][10]['reads_flags']=True
        self.assertRaisesRegex(ValueError,'more than 16',cuts.Listing(d).propose)

    def test_cycle(self):
        g=cuts.Listing(real('nested'))
        self.assertRaisesRegex(ValueError,'cycle',g.validate,set())

    def test_hidden_cycle(self):
        g=cuts.Listing(real('bump'))
        self.assertRaisesRegex(ValueError,'hidden call',g.validate,set())

    def test_call_and_continuation(self):
        g=cuts.Listing(real('bump'))
        for i in (10,11):
            self.assertRaisesRegex(ValueError,'implicit',g.validate,g.propose()|{i})

    def test_tail(self):
        d=sample(3)
        d['calls']=[dict(index=2,tail=True)]
        d['instructions'][2].update(op='jump',next=[-42])
        self.assertEqual(self.compare(d),set())

    def test_flags(self):
        d=sample(201)
        r=d['instructions']
        r[60]['writes_flags']=True
        r[140]['reads_flags']=True
        self.assertRaisesRegex(ValueError,'live flags',cuts.Listing(d).validate,{100})
        self.assertFalse(self.compare(d))

    def test_address_join(self):
        for op in ('adr','adrp'):
            d=sample(9)
            r=d['instructions']
            r[0].update(op='cbz',next=[1,3])
            r[1].update(op=op,writes=['x9'])
            r[2].update(op='addImm',reads=['x9'],writes=['x8'])
            r[4].update(op='ldrU',reads=['x8'],writes=['x3'],data=dict(base='x8',base_moves_by=0))
            g=cuts.Listing(d)
            g.validate({3})  # ADR and the result of ADD are whole.
            if op=='adrp':
                self.assertRaisesRegex(ValueError,'live address',g.validate,{2})
            g.validate({5})

    def test_address_backedge(self):
        d=sample(6)
        r=d['instructions']
        r[1].update(reads=['x8'])
        r[2].update(op='adrp',writes=['x8'])
        r[3].update(op='cbz',next=[1,4])
        self.assertRaisesRegex(ValueError,'live address',cuts.Listing(d).validate,{1})
        self.assertEqual(self.compare(d),{2})

    def test_movk(self):
        d=sample(201)
        d['instructions'][99].update(op='movz',writes=['x9'])
        d['instructions'][101].update(op='movk',reads=['x9'],writes=['x9'])
        for i in (100,101):
            self.assertRaisesRegex(ValueError,'partial constant',cuts.Listing(d).validate,{i})
        self.assertEqual(self.compare(d),{99})

    def test_invalid(self):
        d=sample(5)
        d['instructions'][2]['next']=[99]
        self.assertRaisesRegex(ValueError,'invalid exit',cuts.Listing,d)

    def test_whole(self):
        d=sample(6)
        rows=d['instructions']
        rows[1].update(op='adr',writes=['x4'])
        rows[3].update(reads=['x4'])
        cuts.Listing(d).validate({2})
        rows[1].update(op='adrp')
        rows[3].update(op='ldrU',data=dict(base='x4',base_moves_by=0),writes=['x9'])
        rows[4].update(reads=['x9'])
        g=cuts.Listing(d)
        g.validate({4})
        self.assertRaisesRegex(ValueError,'live address',g.validate,{3})
    def test_implicit(self):
        d=sample(7)
        d['calls']=[dict(index=3,tail=False)]
        r=d['instructions']
        r[1].update(op='adrp',writes=['x3'])
        r[2].update(op='ldrU',reads=['x3'],writes=['x4'],data=dict(base='x3',base_moves_by=0))
        r[3].update(op='bl',writes=['x3'])
        self.assertFalse(cuts.Listing(d).propose())
        r[1].update(writes=['x20'])
        r[2].update(op='nop',reads=[],writes=[],data=None)
        r[5].update(op='addImm',reads=['x20'],writes=['x20'])
        g=cuts.Listing(d)
        self.assertFalse(g.propose())
        self.assertRaisesRegex(ValueError,'live address',g.validate,{5})
    def test_total(self):
        for total in [400,401]:
            d=sample(2*total-1)
            for i in range(1,len(d['instructions']),2):
                d['calls'].append(dict(index=i,tail=False))
                d['instructions'][i].update(op='bl')
            g=cuts.Listing(d)
            if total==400:
                self.assertEqual(sum(g.validate(g.propose()).values()),total)
            else:
                self.assertRaisesRegex(ValueError,'more than 400 ways in the function',g.propose)
    def test_message(self):
        d=sample(4)
        d['instructions'][1].update(next=[1,2],reads_flags=True)
        d['instructions'][0].update(writes_flags=True)
        self.assertRaisesRegex(ValueError,'choose cuts by hand, one in each loop',cuts.Listing(d).propose)

    def test_proposals(self):
        """The printed line is what is expected here, and paths and memory accept it word for word."""
        for name, says in SAYS.items():
            with self.subTest(name=name):
                run = tool("cuts", place / "OpenDoor" / (name + ".json"))
                self.assertEqual((run.returncode, run.stdout), (0, " ".join(f"--cut {n}" for n in CUTS[name]) + "\n"), run.stderr)
                self.compare(real(name))
                if CUTS[name] != HAND[name]:      # The others ran in setUpModule.
                    with tempfile.TemporaryDirectory() as out:
                        write(name, out, run.stdout.split())

    def test_bad_file(self):
        """A file that is no listing ends with a message and an exit code, not with a trace, and prints no options."""
        for text in ("", "{}", "[]", '{"schema": 1}'):
            with self.subTest(text=text), tempfile.TemporaryDirectory() as out:
                Path(out, "a.json").write_text(text)
                run = tool("cuts", Path(out, "a.json"))
                self.assertEqual((run.returncode, run.stdout), (2, ""))
                self.assertNotIn("Traceback", run.stderr)


class Join(unittest.TestCase):
    def test_sizes(self):
        for name, sizes in SIZES.items():
            with self.subTest(name=name):
                data = join.render(memory(name).read_text())
                self.assertEqual([len(p) for p in join.Graph(memory(name).read_text()).paths.values()], sizes)
                self.assertEqual(data["Author"].count(":= _"), 1 + 2 * len(sizes))      # model, and for each cut a condition and a rank
                self.assertIn("Works code", data["Proof"])

    def test_limit(self):
        """64 ways from one cut are read, 65 are refused before anything is built or written."""
        source = memory("nested").read_text()
        part = re.search(r"^theorem way0 .*?(?=^theorem way1 )", source, re.M | re.S)[0]

        def planted(total):
            more = "".join(part.replace("theorem way0 ", f"theorem way{j} ") for j in range(10, 8 + total))
            return source.replace("theorem prove ", more + "theorem prove ", 1)
        self.assertEqual(len(join.Graph(planted(64)).paths["0"]), 64)
        with tempfile.TemporaryDirectory() as folder:
            file, out = Path(folder, "Memory.lean"), Path(folder, "out")
            file.write_text(planted(65))
            with patch.object(join.Graph, "expand", side_effect=AssertionError("built before counting")):
                with self.assertRaisesRegex(ValueError, "^cut 0: more than 64 .*another cut"):
                    join.generate(file, out)
            self.assertFalse(out.exists())

    def test_foreign_file(self):
        """A Pieces.lean that `join` did not write stays as it is."""
        with tempfile.TemporaryDirectory() as folder:
            file = Path(folder, "Pieces.lean")
            file.write_text("mine")
            with self.assertRaisesRegex(ValueError, "namespace"):
                join.generate(memory("nested"), file.parent)
            self.assertEqual(([p.name for p in file.parent.iterdir()], file.read_text()), (["Pieces.lean"], "mine"))

    def test_repeated(self):
        for f in SIZES:
            with tempfile.TemporaryDirectory() as tmp:
                out=Path(tmp)/'new'
                def snapshot():
                    return {p.name:p.read_bytes() for p in out.iterdir()}
                join.generate(memory(f),out)
                orig=snapshot()
                join.generate(memory(f),out)
                self.assertEqual(snapshot(),orig)
                keep=[out/(s+'.lean') for s in ['Author','Proof']]
                for p in keep:
                    p.write_text('hand edits\n')
                times=[p.stat().st_mtime_ns for p in keep]
                (out/'Pieces.lean').write_text(orig['Pieces.lean'].decode()+'-- stale\n')
                join.generate(memory(f),out)
                self.assertEqual(times,[p.stat().st_mtime_ns for p in keep])
                self.assertEqual([p.read_text() for p in keep],['hand edits\n']*2)
                self.assertEqual(snapshot()['Pieces.lean'],orig['Pieces.lean'])

    def test_calls(self):
        data=join.render(memory('bump').read_text())
        self.assertIn('x21 = a1',data['Author'])
        self.assertIn('x19.toNat < m.d.length',data['Author'])
        self.assertNotRegex(data['Pieces'],r'\bOpen1[01]\b')
        self.assertEqual(data['Pieces'].count('call10 c'),3)
        self.assertIn('OpenDoor.inc.result',data['Pieces'])
        self.assertNotIn('@rank',data['Author'])

    def test_unknown(self):
        source=memory('bump').read_text()
        for before,after,decl in [('(when0 :','(strange :','way0'),
                                  ('theorem way8 ','theorem branch8 ','branch8'),
                                  ('(when0 : x1 =','(when0 : mystery x1 =','way0'),
                                  ('(next : From8','(next : To8','way1'),
                                  ('(in15 :','(in15 : let unknown :=','way6')]:
            bad=source.replace(before,after,1)
            line=bad[:bad.index('theorem '+decl+' ')].count('\n')+1
            with self.assertRaisesRegex(ValueError,f'{decl} line {line}:'):
                join.render(bad)

    def test_fail_before_write(self):
        with tempfile.TemporaryDirectory() as tmp:
            bad=Path(tmp)/'Memory.lean'
            bad.write_text(memory('nested').read_text().replace('theorem way3 ','theorem way333 '))
            with self.assertRaisesRegex(ValueError,'way333 line .*expected way3'):
                join.generate(bad,bad.parent/'out')
            self.assertFalse((bad.parent/'out').exists())

    def plant(self,edit,reason):
        original=join.Graph.pieces
        def damaged(graph):
            text='\n'.join(original(graph))
            changed=edit(text)
            self.assertNotEqual(text,changed)
            return changed.split('\n')
        with patch.object(join.Graph,'pieces',damaged):
            with self.assertRaisesRegex(ValueError,reason):
                join.render(memory('bump').read_text())

    def test_missing_way(self):
        def omit(s):
            s=re.sub(r'  \| w0\n.*?(?=  \| w1\n)','',s,flags=re.S)
            return re.sub(r'  \| w0 h0 h1 =>\n    exact way0 c h0 h1\n','',s)
        self.plant(omit,'way0 line .*no theorem application')

    def test_exchange(self):
        self.plant(lambda s:s.replace('(0#64) x21 x22','(0#64) x22 x21'),
                   'way2 line .*incorrect successor arguments')

    def test_no_descent(self):
        self.plant(lambda s:re.sub(r'^      \(less : rank15 .* < rank8 .*\)\n','',s,flags=re.M),
                   'way2 line .*strict decrease')


    def test_let_width(self):
        source=memory('bump').read_text()
        bad=source.replace('when0 : x1 =','when0 : let v0 : BitVec 64 := 1\n      v0.toNat = 1 ∧ x1 =',1)
        rendered=join.render(bad)['Pieces']
        self.assertTrue('((1 : BitVec 64)).toNat = 1' in rendered)
        self.assertIn('((1 : BitVec 32))',join.expr('let v1 : BitVec 32 := 1\nv1'))

    def test_expansion_limit(self):
        # Small enough to exercise the old generator too.
        defs=['let v0 : BitVec 64 := x1']
        defs.extend(f'let v{i} : BitVec 64 := v{i-1} + v{i-1}' for i in range(1,15))
        bad=memory('bump').read_text().replace('when0 : x1 =','when0 : '+'\n'.join(defs)+'\nv14 =',1)
        with self.assertRaisesRegex(ValueError,r'way0 line \d+: .*expansion'):
            join.render(bad)

    def test_audit_guard(self):
        self.plant(lambda s:s.replace('(h0 : x1 = 0#64)','(h0 : False)',1),'way0 line .*guard')

    def test_audit_result(self):
        self.plant(lambda s:s.replace('(h1 : model m0 a1 = (0#64, m))','(h1 : True)',1),
                   'way0 line .*result')

    def test_audit_guard_order(self):
        self.plant(lambda s:re.sub(r'(      \(h3 : [^\n]+\))\n(      \(h4 : [^\n]+\))',r'\2\n\1',s,count=1),
                   'way3 line .*guard')

    def test_audit_chain(self):
        # Both calls and all ways still occur elsewhere.
        self.plant(lambda s:s.replace('call10 c','call11 c',1),'way3 line .*chain')
        self.plant(lambda s:s.replace('OpenDoor.inc.result','OpenDoor.wrong.result',1),'way3 line .*chain')
        self.plant(lambda s:s.replace('way6 c h0 h1','way6 c h1 h0',1),'way3 line .*chain')

    def test_claim_block(self):
        source=memory('bump').read_text()
        for a,b in [('Works code','Works code --'),('Works code','Works other'),
                    ('(value model)','(value model)\n    ∧ False'),
                    ('(value model)','(value model)\n\n  ∨ True'),
                    ('def Claim (model : Mem','def Claim (model : Nat'),
                    ('(value model)','(value model) -- tail')]:
            with self.subTest(edit=b),self.assertRaisesRegex(ValueError,r'Claim line \d+'):
                self.assertIn(a,source)
                join.render(source.replace(a,b,1))

    def test_other_function(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)
            join.generate(memory('bump'),out)
            def snapshot():
                return {p.name:p.read_bytes() for p in out.iterdir()}
            old=snapshot()
            with self.assertRaisesRegex(ValueError,r'Author\.lean.*Proof\.lean'):
                join.generate(memory('nested'),out)
            self.assertEqual(snapshot(),old)

    def test_hand_signatures(self):
        for file,a,b in [('Author','def cond8 ','def cond99 '),
                         ('Author','(x21 : BitVec 64)','(x21 : Nat)'),
                         ('Author','def model (m0 : Mem)','def model (m0 : Nat)'),
                         ('Proof','open8 : Open8','open8 : Open15'),
                         ('Proof','Works code','Works other')]:
            with self.subTest(edit=b),tempfile.TemporaryDirectory() as tmp:
                out=Path(tmp)
                join.generate(memory('bump'),out)
                p=out/(file+'.lean')
                self.assertIn(a,p.read_text())
                p.write_text(p.read_text().replace(a,b,1))
                old={q:q.read_bytes() for q in out.iterdir()}
                with self.assertRaisesRegex(ValueError,p.name):
                    join.generate(memory('bump'),out)
                self.assertEqual({q:q.read_bytes() for q in out.iterdir()},old)

    def test_new_obligations(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp)/'out'
            join.generate(memory('bump'),out)
            src=Path(tmp)/'Memory.lean'
            src.write_text(memory('bump').read_text().replace('when0 : x1 = 0#64','when0 : x1 = 1#64',1))
            old={q:q.read_bytes() for q in out.iterdir()}
            with self.assertRaisesRegex(ValueError,r'Author\.lean.*Proof\.lean'):
                join.generate(src,out)
            self.assertEqual({q:q.read_bytes() for q in out.iterdir()},old)

    def test_forms(self):
        for a,b,why in [
          ('(.bits 0 0 64)','(.bits 0 0 32)','the result has 32 bits'),
          ('(.bits 0 0 64)','(.bits 2 0 64)','result is in x2'),
          ('(.bits 0 0 64)','(.void)','nothing is returned'),
          ('Works code','Claim.Anywhere fun base => Works (code base)','any address'),
          ('Works code','WorksSigned code','signed return address'),
          ('Works code','WorksVector code','vector registers'),
          ('Works code','WorksWith [help_] 0 [] code','assumed functions')]:
            self.assertIn(a,memory('nested').read_text())
            with self.subTest(form=b),self.assertRaisesRegex(ValueError,why+'.*Prove the loop by hand'):
                join.render(memory('nested').read_text().replace(a,b,1))
    def test_count(self):
        self.assertEqual(len(list(chain(6,2).expand('0',{},[],[],[]))),64)
        with self.assertRaisesRegex(ValueError,'cut 0: more than 64 .*another cut'):
            next(chain(8,3).expand('0',{},[],[],[]))
    def test_no_file(self):
        with tempfile.TemporaryDirectory() as d:
            r=tool('join',Path(d)/'Memory.lean','--out',Path(d)/'out')
            self.assertEqual(r.returncode,2)
            self.assertIn('No such file',r.stderr)
            self.assertNotIn('Traceback',r.stderr)
            self.assertFalse((Path(d)/'out').exists())
    def test_stale(self):
        old=join.render(memory('nested').read_text())['Author']
        changed=old.replace('-- join obligations ','-- join obligations 0')
        self.assertIn('Give another folder with --out',join.hand_problem('Author',old,changed))


if __name__ == '__main__':
    unittest.main()
