# SPDX-License-Identifier: Apache-2.0
"""Write the frame of a proof for a function with several loops: small
goals about lists and numbers, one for each way. Read
docs/by-hand/loops-in-pieces.md first.

Use a fixed address and a 64-bit result in x0. Prove the loop by hand
for other results, nothing returned, files loaded at any address, tables
of the program, a signed return address, vector registers or assumed
functions. At most 64 ways from each cut, the ways behind a call included.
"""
import argparse
from hashlib import sha256
import re
from pathlib import Path
from dataclasses import dataclass

def require(ok, why='unsupported signature'):
    if not ok:
        raise ValueError(why)

def words(*args):
    return ' '.join(x for x in args if x)

def flat(s):
    return ' '.join(s.split())

def groups(s):
    """Split at top-level whitespace. Keep grouped Lean terms intact."""
    stack, start = [], 0
    for i,c in enumerate(s+' '):
        if c in '([{':
            stack.append(')]}'['([{'.index(c)])
        elif c in ')]}':
            require(stack and stack.pop()==c,'unbalanced expression')
        elif c.isspace() and not stack:
            if i>start:
                yield s[start:i]
            start=i+1
    require(not stack,'unclosed expression')

MAX_EXPANSION=65536  # characters, including intermediate local definitions

def sub(s, env, limit=MAX_EXPANSION):
    # Charge before re.sub allocates the expanded string.
    left=limit-len(s)
    def replace(m):
        nonlocal left
        value=env.get(m[0],m[0])
        left-=len(value)-len(m[0])
        require(left>=0,f'expression expansion exceeds {MAX_EXPANSION} characters')
        return value
    require(left>=0,f'expression expansion exceeds {MAX_EXPANSION} characters')
    return re.sub(r'(?<!\.)\b(?:x\d+|m|r|f|v\d+)\b',replace,s)

def expr(s):
    lets={}
    left=MAX_EXPANSION
    lines=s.strip().splitlines()
    for line in lines[:-1]:
        a=re.fullmatch(r'\s*let (v\d+) : (BitVec \d+) := (.+)',line)
        require(a,'unsupported local definition')
        lets[a[1]]=sub(f'(({a[3]} : {a[2]}))',lets,left)
        left-=len(lets[a[1]])
    t=sub(flat(lines[-1]),lets,left)
    require(not re.search(r'\b(?:let|by)\b',t),'unsupported expression')
    return t

def check_value(term,registers,callee,allow_result=False):
    """Free names of the emitted value language, after expanding local lets.
    Dot projections and type-specific operations are checked by Lean.
    """
    allowed={'m','m0','Nat','BitVec','Int','if','then','else','with','True','False',
             'List','Bool','true','false',*registers}
    if callee:
        allowed.update(['f','OpenDoor'])
    allowed.update(re.findall(r"\b(\w+)\s*:=",term))
    if allow_result:
        allowed.add('r')
    for atom in re.findall(r'(?<![.\w])([A-Za-z_]\w*)',term):
        require(atom in allowed,f'unknown value name {atom}')

def bind(d):
    return ' '.join(f'({x} : {t})' for x,t in d.items())

def names(d):
    return ' '.join(d)

@dataclass
class Edge:
    name:str
    src:str
    tests:list
    dst:str
    args:list
    callee:str
    where:str

@dataclass
class PathCase:
    tag:str
    fields:list
    dest:str
    args:str
    proof:str
    trace:list

class TooMany(ValueError):
    pass

class Graph:
    def __init__(self,s):
        self.reg={}
        self.edges={}
        self.counts={}
        ns=re.search(r'^namespace (OpenDoor\.\w+)$',s,re.M)
        require(ns,'namespace line 1: missing OpenDoor namespace')
        self.ns=ns[1]
        self.locations={}
        self.at=False
        self.enders={}
        self.callees=set()
        self.where='line 1'
        try:
            self.explain_claim(s)
            self.read(s)
            self.check()
            self.read_claim(s)
        except TooMany:
            raise
        except (ValueError,KeyError,IndexError,TypeError) as e:
            raise ValueError(f'{self.where}: {e}') from None

    def explain_claim(self,s):
        # Diagnose generated forms before parsing From, whose shape can also
        # change. Only read_claim can accept a statement.
        m=re.search(r'^def Claim [^\n]*:=\n  ([^\n]+)',s,re.M)
        if not m:
            return
        self.where=f'Claim line {s.count(chr(10),0,m.start())+1}'
        body=m[1]
        reason=None
        if body.startswith('Claim.Anywhere '):
            reason='the file can be loaded at any address'
        elif body.startswith('WorksWith [] '):
            reason='the function uses tables of the program'
        elif body.startswith('WorksWith '):
            reason='the claim uses assumed functions'
        elif body.startswith('WorksSigned '):
            reason='the function has a signed return address'
        elif body.startswith('WorksVector '):
            reason='the function uses vector registers'
        elif '(.void)' in body:
            reason='nothing is returned'
        elif bits:=re.search(r'\(\.bits (\d+) (\d+) (\d+)\)',body):
            reg,offset,width=bits.groups()
            if width!='64':
                reason=f'the result has {width} bits'
            elif reg!='0':
                reason=f'the result is in x{reg} instead of x0'
            elif offset!='0':
                reason='the result does not start at bit zero of x0'
        if reason:
            raise ValueError(f"join can't do this kind of function yet: {reason}. Prove the loop by hand.")

    def read_claim(self,s):
        # memory.py emits exactly one fixed-address scalar Claim in section 2.
        starts=list(re.finditer(r'^[ \t]*def\s+Claim\b',s,re.M))
        at=starts[0].start() if starts else 0
        self.where=f'Claim line {s.count(chr(10),0,at)+1}'
        require(len(starts)==1,'expected one Claim')
        block,sep,_=s[at:].partition('\n\n/-! ## 3. The memory at one moment of the run -/\n')
        typ=' → '.join(['Mem',*self.reg['0'].values(),self.ret])
        header=f'def Claim (model : {typ}) : Prop :=\n  '
        require(sep and block.startswith(header),'unsupported Claim block or model signature')
        self.claim=block[len(header):]
        callee=r'OpenDoor\.\w+\.code'
        m=re.fullmatch(rf'Works code \[((?:{callee}(?:, {callee})*)?)\] blocks arrays \[\] \[\] '
                       r'false 18 \(\.bits 0 0 64\) \[\] allowed \(fun _ _ _ => \d+\) none \(value model\)',self.claim)
        require(m,'expected complete Works statement')
        calls=m[1].split(', ') if m[1] else []
        require(sorted(calls)==sorted(n+'.code' for n in self.callees),'wrong callee list')

    def read(self,s):
        # Inventory the interface separately so an unfamiliar theorem cannot
        # disappear between the last known edge and the entry theorem.
        first=re.search(r'^def From',s,re.M)
        require(first,'missing From definitions')
        self.inventory={}
        for a in re.finditer(r'^(?:[ \t]*(?:@\[[^]\n]*\]\s+|(?:private|protected|noncomputable|public)\s+)*)(?:theorem|lemma|def|abbrev|opaque)\s+([^\s({:]+)',s,re.M):
            if a.start()<first.start():
                continue
            name=a[1]
            self.where=f'{name} line {s.count(chr(10),0,a.start())+1}'
            require(re.fullmatch(r'From\d+|way\d+|call\d+|prove(?:_at)?|Ctx\.\w+_count',name),
                    'unknown declaration in the cut interface')
            if re.fullmatch(r'way\d+|call\d+',name):
                require(name not in self.inventory,'duplicate theorem')
                self.inventory[name]=self.where
        seq=0
        for a in re.finditer(r'^(?:[ \t]*(?:(?:@\[[^\n]*?\]|private|protected|noncomputable)\s+)*(?:def|theorem|lemma|abbrev)\s+)(From\w*|way\w*|call\w*|prove\w*|Call\.\w+_count)\b',s,re.M):
            name=a[1]
            self.where=f'{name} line {s.count(chr(10),0,a.start())+1}'
            if name.startswith('Call.'):
                line=s[a.end():].splitlines()[0]
                b=re.fullmatch(r' \(call : Call E s m0\) : (m0\.\w+\.length = (?:\(arg 64 s \d+\)\.toNat|\d+)) := .*',line)
                require(b)
                self.counts[name[5:]]=re.sub(r'\(arg 64 s (\d+)\)',r'a\1',b[1])
                continue
            stop=re.search(r' :=(?: by)?\n',s[a.end():])
            require(stop)
            sig=s[a.end():a.end()+stop.start()].strip()
            if name.startswith('From'):
                b=re.fullmatch(r'From(\d+)',name)
                require(b)
                n=b[1]
                b=re.fullmatch(r'\(plan : AccessPlan\) \(E : Env\) \(s : State\) \(m0 : Mem\) \(r : (BitVec 64(?: × Mem)?)\) \(m : Mem\)(.*?) : Prop',flat(sig))
                require(b and n not in self.reg)
                require(not self.reg or self.ret==b[1])
                self.ret=b[1]
                d=dict(re.findall(r'\((x\d+) : (BitVec 64|Nat)\)',b[2]))
                require(bind(d)==b[2].strip())
                self.locations[n]=self.where
                self.reg[n]=d
                self.edges[n]=[]
                continue
            if name in ('prove','prove_at'):
                self.enders[name]=(flat(sig),self.where)
                self.at |= name=='prove_at'
                continue
            require(re.fullmatch(r'way\d+|call\d+',name))
            if name.startswith('way'):
                require(name=='way'+str(seq),f'expected way{seq}')
                seq+=1
            fields=list(groups(sig))
            k=fields.index(':')
            src=fields[k+1][4:]
            d=self.reg[src]
            require(fields[k:]==[':',f'From{src}','plan','E','s','m0','r','m',*d])
            head=['(c : Ctx plan E s m0)',f'{{r : {self.ret}}}','{m : Mem}',*(f'{{{x} : {t}}}' for x,t in d.items())]
            require(fields[:len(head)]==head)
            tail=fields[len(head):k]
            callee=''
            if name.startswith('call'):
                b=re.fullmatch(r'\(callee : (OpenDoor\.\w+)\.Claim f\)',tail[1])
                require(b and tail[0].startswith('{f : '+b[1]+'.Mem → ') and name=='call'+src)
                callee=b[1]
                self.callees.add(callee)
                tail=tail[2:]
            tests=[]
            dst=None
            args=[]
            for j,g in enumerate(tail):
                require(g.startswith('(') and g.endswith(')'))
                key,val=g[1:-1].split(' :',1)
                if key=='same':
                    require(flat(val)=='m = m0 := by rfl' and dst=='' and j==len(tail)-1)
                    tests.append((key,'m = m0'))
                    continue
                t=expr(val)
                require(dst is None)
                require(not re.search(r'\b(?:State|Env|by)\b|[;`]',t),'unsupported value expression')
                if key=='next':
                    z=list(groups(t))
                    require(re.fullmatch('From[0-9]+',z[0]) and z[1:6]==['plan','E','s','m0','r'])
                    dst=z[0][4:]
                    args=z[6:]
                    require(dst in self.reg,f'unknown From{dst}')
                    require(len(args)==1+len(self.reg[dst]),'wrong next arguments')
                    for value in args:
                        check_value(value,d,callee)
                else:
                    if key=='result':
                        require(t.startswith('r = '))
                        dst=''
                    else:
                        require(re.fullmatch(r'(in|when|le)\d+[ab]?',key),f'unknown condition {key}')
                        require(not re.search(r'\b(?:plan|E|s|r|From\d+)\b',t))
                    check_value(t,d,callee,key=='result')
                    tests.append((key,t))
            require(dst is not None and (not callee or dst),'expected next or result')
            if dst=='' and self.ret=='BitVec 64' and self.counts:
                require(tests[-1][0]=='same','missing same condition')
            self.edges[src].append(Edge(name,src,tests,dst,args,callee,self.where))

    def check(self):
        self.where=self.locations.get('0','From0 line 1')
        reg=self.reg['0']
        require(all(v=='BitVec 64' for v in reg.values()))
        self.orig={x.replace('x','a'):t for x,t in reg.items()}
        self.params=words('m0',names(self.orig))
        self.decl=words('(m0 : Mem)',bind(self.orig))
        for key,(sig,self.where) in self.enders.items():
            at=key=='prove_at'
            args=' '.join(f's.regs.gpr[{x[1:]}]' if at else x for x in reg)
            typ=' → '.join(['Mem',*reg.values(),self.ret])
            more='' if at or not reg else ' '+bind(reg)
            require(sig==f'{{model : {typ}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}} (_ : Ctx plan E s m0){more}, From0 plan E s m0 ({words("model m0",args)}) {words("m0",args)}) : Claim model')
        require(self.enders,'missing prove or prove_at')
        for name,where in self.inventory.items():
            self.where=where
            require(any(e.name==name for es in self.edges.values() for e in es),'unparsed theorem')
        hidden=set()
        for n,es in self.edges.items():
            self.where=self.locations[n]
            require(es,f'From{n} has no way')
            for e in es:
                self.where=e.where
                if e.callee:
                    require(len(es)==1)
                    hidden.update([n,e.dst])
        self.cuts=[n for n in self.reg if n not in hidden]
        require('0' in self.cuts)
        totals={}
        for n in self.cuts:
            self.limit(n,totals)
        self.paths={n:list(self.expand(n,{},[],[],[])) for n in self.cuts}
        used={k for paths in self.paths.values() for p in paths for k in p.trace}
        for es in self.edges.values():
            for e in es:
                self.where=e.where
                require(e.name in used,'missing path')

    def limit(self,start,totals):
        # Saturating path count on the graph with visible cuts as stops.
        # Use an explicit stack. Count parallel edges even for identical targets.
        pending=set()
        visible=set(self.cuts)
        stack=[(start,False)]
        while stack:
            n,finish=stack.pop()
            if n in totals:
                continue
            if finish:
                pending.remove(n)
                count=0
                for e in self.edges[n]:
                    count+=1 if not e.dst or e.dst in visible else totals[e.dst]
                    if count>64:
                        raise TooMany(f'cut {start}: more than 64 alternatives; put another cut behind cut {start}, '
                                      'where several ways meet or between two calls')
                totals[n]=count
                continue
            require(n not in pending,'cycle through call sites')
            pending.add(n)
            stack.append((n,True))
            for e in self.edges[n]:
                if e.dst and e.dst not in visible:
                    stack.append((e.dst,False))

    def expand(self,n,env,fields,trace,apps):
        if not trace:
            self.limit(n,{})
        for e in self.edges[n]:
            self.where=e.where
            require(e.name not in trace,'cycle through call sites')
            env1=dict(env)
            env1['r']='model '+self.params
            app=e.name+' c'
            if e.callee:
                env1['f']=e.callee+'.model'
                app+=f' (f := {e.callee}.model) {e.callee}.result'
            hs=fields.copy()
            for key,t in e.tests:
                h='h'+str(len(hs))
                hs.append((h,key,sub(t,env1)))
                app+=' '+h
            vals=[sub(t,env1) for t in e.args]
            seq=trace+[e.name]
            if e.dst and e.dst not in self.cuts:
                nxt=dict(zip(['m',*self.reg[e.dst]],vals))
                yield from self.expand(e.dst,nxt,hs,seq,apps+[app])
                continue
            args=words(self.params,names(vals))
            if e.dst:
                hs.extend([('post','post',f'cond{e.dst} {args}'),('less','less',f'rank{e.dst} {args} < @rank')])
                app+=f' (go{e.dst} {names(vals)} post less)'
            for a in reversed(apps):
                app=a+' ('+app+')'
            yield PathCase('w'+'_'.join(re.findall(r'\d+',k)[0] for k in seq),hs,e.dst,args,app,seq)

    def proposals(self):
        # Forward must analysis. Each fact maps a live value to an original.
        facts={'0':dict(zip(['m',*self.reg['0']],['m0',*self.orig]))}
        pending=['0']
        incoming={n:[] for n in self.cuts}
        while pending:
            n=pending.pop()
            for p in self.paths.get(n,[]):
                if not p.dest:
                    continue
                j=p.dest
                args=list(groups(p.args))[1+len(self.orig):]
                live=dict(zip(['m',*self.reg[j]],args))
                new={x:facts[n][v] for x,v in live.items() if v in facts[n]}
                if j in facts:
                    new={x:v for x,v in new.items() if facts[j].get(x)==v}
                if facts.get(j)!=new:
                    facts[j]=new
                    pending.append(j)
                rev={v:x for x,v in live.items() if re.fullmatch(r'm|x\d+',v)}
                incoming[j].append({sub(t,rev) for _,k,t in p.fields if re.match(r'(le|in)[0-9]',k)
                                    and set(re.findall(r'\b(?:m|x\d+)\b',t))<=rev.keys() and '[' not in t})
        for n in self.cuts:
            inv=[f'{x} = {v}' for x,v in facts.get(n,{}).items()]
            if n!='0' and incoming[n]:
                inv+=sorted(set.intersection(*incoming[n]))
            bounds=[{t for _,k,t in p.fields if re.match(r'(le|in)[0-9]',k)} for p in self.paths[n]]
            yield n,inv,sorted(set.intersection(*bounds))

    def header(self,mod):
        imports=[self.ns+'.'+mod]
        if mod=='Memory':
            imports += [x+'.Proof' for x in sorted(self.callees)]
        return ['module',*('public import '+m for m in imports),'@[expose] public section',
                'namespace '+self.ns,
                'open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std',
                'set_option linter.unusedVariables false','']

    def author(self):
        out=self.header('Memory')+[f'def model {self.decl} : {self.ret} := _','',
            '-- a* are immutable inputs. Put helper definitions and lemmas here.']
        for n,inv,bounds in self.proposals():
            d=words(self.decl,'(m : Mem)',bind(self.reg[n]))
            out+=['','-- Proposed incoming facts: '+', '.join(inv or ['none inferred']),
                  '-- Proposed required bounds: '+', '.join(bounds or ['none inferred']),
                  f'def cond{n} {d} : Prop := _',f'def rank{n} {d} : Nat := _']
        return out

    def pieces(self):
        out=self.header('Author')
        orig=self.params
        ctx='(plan : AccessPlan) (E : Env) (s : State)'
        model=f'(model {orig})'
        args={n:words('m',names(d)) for n,d in self.reg.items()}
        dec={n:words('(m : Mem)',bind(d)) for n,d in self.reg.items()}
        def good(n):
            return f'From{n} plan E s m0 {model} {args[n]}'
        def cond(n):
            return f'cond{n} {orig} {args[n]}'
        def rank(n):
            return f'rank{n} {orig} {args[n]}'
        initial=words('m0',names(self.orig))
        out+=[f'def Ready : Prop := ∀ {self.decl}, '+''.join(t+' → ' for t in self.counts.values())+f'cond0 {orig} {initial}','']
        allAt=[]
        steps=[]
        for n,paths in self.paths.items():
            full=words(orig,args[n])
            d=words(self.decl,dec[n])
            out+=[f'inductive Step{n} {d} : Prop where']
            dests=sorted({p.dest for p in paths if p.dest})
            for p in paths:
                out+=[f'  | {p.tag}']
                for h,k,t in p.fields:
                    out+=[f'      ({h} : {t.replace("@rank",rank(n))})']
                out+=[f'      : Step{n} {full}']
            out+=['',f'def Open{n} : Prop := ∀ {d}, {cond(n)} → Step{n} {full}','',
                  f'theorem piece{n} {ctx} {d} (c : Ctx plan E s m0) (op : Open{n})',
                  f'    (ok : {cond(n)}) (k : Nat) (eq : {rank(n)} = k)']
            for j in dests:
                out+=[f'    (go{j} : ∀ {dec[j]}, {cond(j)} → {rank(j)} < k → {good(j)})']
            out+=[f'    : {good(n)} := by',f'  subst k',f'  cases op {full} ok with']
            for p in paths:
                out+=[f'  | {p.tag} '+names(h for h,_,_ in p.fields)+' =>',f'    exact {p.proof}']
            out+=['']
            allAt.append(f'(∀ {dec[n]}, {cond(n)} → {rank(n)} = k → {good(n)})')
            steps.append(f'    · intro {args[n]} ok eq\n      exact piece{n} plan E s {full} c op{n} ok k eq'+''.join(
                f'\n        (fun {args[j]} h lt => (ih _ lt){self.proj(j)} {args[j]} h rfl)' for j in dests))
        ops=' '.join(f'(op{n} : Open{n})' for n in self.cuts)
        out+=[f'def AtRank {ctx} {self.decl} (k : Nat) : Prop :=','  '+' ∧\n  '.join(allAt),'',
              f'theorem allRanks {ctx} {self.decl} (c : Ctx plan E s m0) {ops} (k : Nat) :',
              f'    AtRank plan E s {orig} k := by','  induction k using Nat.strongRecOn with',
              '  | ind k ih =>','    refine '+('⟨'+', '.join('?_ ' for _ in steps)+'⟩' if len(steps)>1 else '?_'),*steps,'']
        xs=' '.join(f's.regs.gpr[{x[1:]}]' if self.at else x for x in self.reg['0'])
        start=words('m0',xs)
        counts=names('c.call.'+x for x in self.counts)
        out += [f'theorem joined (init : Ready) {ops} : {self.claim} := by',
                '  apply '+('prove_at' if self.at else 'prove'),
                words('  intro plan E s m0 c','' if self.at else xs),
                f'  exact (allRanks plan E s {start} c '+names('op'+i for i in self.cuts)+f' (rank0 {start} {start})){self.proj("0")} {start} (init {start} {counts}) rfl']
        return out

    def proj(self,n):
        i=self.cuts.index(n)
        return '.2'*i+('.1' if i+1<len(self.cuts) else '')

    def proof(self):
        out=self.header('Pieces')+['theorem ready : Ready := by','  intro '+words(self.params,names(self.counts)),'  exact _','']
        for n,ps in self.paths.items():
            out+=[f'theorem open{n} : Open{n} := by',f'  intro {self.params} m {names(self.reg[n])} ok']
            out+=split_tree(n,ps)
            out+=['']
        out+=[f'theorem result : {self.claim} :=', '  joined ready '+names('open'+n for n in self.cuts),'','#print axioms result']
        return out

def opposite(a,b):
    """The same guard can use a local let on just one side of a split.
    Compare the outer annotation for choosing cases only. Keep both original
    types in Step, and use the annotated term for the by_cases when available.
    """
    if b==f'¬({a})':
        return a
    lhs,eq,right=a.rpartition(' = ')
    other,ne,tail=b.rpartition(' ≠ ')
    if not eq or not ne or right!=tail:
        return None
    if lhs==other:
        return a
    for typed,plain in ((lhs,other),(other,lhs)):
        m=re.fullmatch(r'\(\((.+) : BitVec \d+\)\)',typed)
        if m and plain=='('+m[1]+')':
            return typed+' = '+right

def split_tree(n,ps,i=0,pad='  '):
    if len(ps)>1 and all(len(p.fields)>i for p in ps):
        h,k,t=ps[0].fields[i]
        vals={p.fields[i][2] for p in ps}
        if len(vals)==1 and k not in ('post','less','result','same'):
            return [pad+f'have {h} : {t} := by first | assumption | omega | exact _']+split_tree(n,ps,i+1,pad)
        for a in sorted(vals):
            if len(vals)==2 and (guard:=opposite(a,next(iter(vals-{a})))):
                out=[pad+f'by_cases {h} : {guard}']
                for flag in [True,False]:
                    xs=[p for p in ps if (p.fields[i][2]==a)==flag]
                    lines=split_tree(n,xs,i+1,pad+'  ')
                    lines[0]=pad+'· '+lines[0][len(pad)+2:]
                    out+=lines
                return out
    if len(ps)==1:
        p=ps[0]
        return [pad+f'refine Step{n}.{p.tag} '+names(h if j<i else '?_' for j,(h,_,_) in enumerate(p.fields))]
    return [pad+'-- Choose among '+', '.join(p.tag for p in ps),pad+'exact _']

def audit(g,lines):
    """Check the printed alternatives against the source graph, before writing.

    Follow every source path independently of Graph.expand. Check the complete
    constructor fields and exact application at the corresponding case label.
    """
    text='\n'.join(lines)
    apps=re.findall(r'\b((?:way|call)\d+) c\b',text)
    for name,where in g.inventory.items():
        require(name in apps,where+': no theorem application')
    for start in g.cuts:
        section=text.split('inductive Step'+start+' ',1)
        require(len(section)==2,g.locations[start]+': missing step')
        section=section[1].split('\ndef Open',1)[0]
        branches={}
        for case in section.split('\n  | ')[1:]:
            tag,*body=case.splitlines()
            require(tag not in branches,g.locations[start]+': duplicate '+tag)
            branches[tag]=[x.strip() for x in body if x.strip()]
        proofs={}
        piece=text.split(f'\ntheorem piece{start} ',1)
        require(len(piece)==2,g.locations[start]+': missing piece')
        for case in piece[1].split('\n\n',1)[0].split('\n  | ')[1:]:
            tag=case.split(' ',1)[0]
            require(tag not in proofs,g.locations[start]+': duplicate proof '+tag)
            proofs[tag]=case.rstrip()
        source=words(g.params,'m',names(g.reg[start]))
        todo=[(start,{},[],[],[])]
        while todo:
            n,env,path,prior,outer=todo.pop()
            for e in g.edges[n]:
                chain=path+[re.search(r'\d+',e.name)[0]]
                scope=dict(env,r='model '+g.params)
                call=[e.name,'c']
                if e.callee:
                    scope['f']=e.callee+'.model'
                    call.extend([f'(f := {e.callee}.model)',e.callee+'.result'])
                expected=prior.copy()
                for key,t in e.tests:
                    h=f'h{len(expected)}'
                    expected.append((h,f'({h} : {sub(t,scope)})',key))
                    call.append(h)
                values=[sub(a,scope) for a in e.args]
                if e.dst and e.dst not in g.cuts:
                    live=dict(zip(['m',*g.reg[e.dst]],values))
                    todo.append((e.dst,live,chain,expected,outer+[words(*call)]))
                    continue
                tag='w'+'_'.join(chain)
                loc=e.where+' '+tag+': '
                require(tag in branches,loc+'missing alternative')
                fields=branches.pop(tag)
                if e.dst:
                    args=words(g.params,*values)
                    expected.append(('post',f'(post : cond{e.dst} {args})','incorrect successor arguments'))
                    expected.append(('less',f'(less : rank{e.dst} {args} < rank{start} {source})','missing or incorrect strict decrease'))
                    call.append(f'(go{e.dst} {names(values)} post less)')
                for i,(h,field,why) in enumerate(expected):
                    if h.startswith('h'):
                        why='incorrect '+(why if why in ('result','same') else 'guard '+why)
                    require(i<len(fields) and fields[i]==field,loc+why)
                require(fields[len(expected):]==[f': Step{start} {source}'],loc+'extra field or wrong Step')
                pattern=names(h for h,_,_ in expected)
                term=' ('.join(outer+[words(*call)])+')'*len(outer)
                require(proofs.pop(tag,None)==f'{tag} {pattern} =>\n    exact {term}',loc+'incorrect application chain')
        require(not branches,g.locations[start]+': unexpected alternatives')
        require(not proofs,g.locations[start]+': unexpected proof branches')

def render(s):
    g=Graph(s)
    pieces=g.pieces()
    audit(g,pieces)
    # Bind both editable files to the obligations, including changes that
    # leave the names of all the cuts unchanged.
    stamp='-- join obligations '+sha256('\n'.join(pieces).encode()).hexdigest()
    files={}
    for name,lines in [('Author',g.author()),('Pieces',pieces),('Proof',g.proof())]:
        if name!='Pieces':
            lines.insert(lines.index('namespace '+g.ns)+1,stamp)
        files[name]='\n'.join(lines+['','end '+g.ns,'end',''])
    return files

def model_type(sig):
    """Normalize renamed and grouped arguments of legacy hand-written models."""
    args=[]
    rest=sig.removeprefix('def model ')
    while rest.startswith('('):
        m=re.match(r'\(([\w ]+) : (Mem|BitVec 64)\)\s*',rest)
        if not m:
            return None,''
        args.extend([m[2]]*len(m[1].split()))
        rest=rest[m.end():]
    return args,rest

def hand_problem(name,old,new):
    ns=re.search(r'^namespace (\S+)$',new,re.M)[1]
    namespaces=re.findall(r'^namespace (\S+)$',old,re.M)
    if namespaces and namespaces[0]!=ns:
        return 'belongs to '+namespaces[0]
    if name=='Pieces':
        if not namespaces:
            return 'has no namespace. Give another folder with --out to preserve this file.'
        return
    stamps=re.findall(r'^-- join obligations .+$',old,re.M)
    if stamps and stamps!=re.findall(r'^-- join obligations .+$',new,re.M):
        return ('Memory.lean has changed, and your files belong to the old one. Give another folder with --out, '
                'and carry your model, conditions and proofs over.')
    # Even when the stamp matches, inspect the actual declaration headers.
    # Legacy files may have no stamp. Preserve free-form notes without a
    # namespace or any declarations, as on a first authoring pass.
    if not namespaces and not re.search(r'^(?:def|theorem|module|public import)\b',old,re.M):
        return
    def headers(text):
        return dict_of_headers(text, r'def (model|cond\d+|rank\d+)' if name=='Author'
                               else r'theorem (ready|open\d+|result)')
    want,got=headers(new),headers(old)
    if name=='Author':
        args,ret=model_type(want.pop('model'))
        if 'model' in got:
            actual,result=model_type(got.pop('model'))
            if args!=actual or result not in ('',ret):
                return 'different model signature'
        elif 'public import '+ns+'.Model' not in old.splitlines():
            return 'missing model'
    for key in sorted(set(want)|set(got)):
        if want.get(key)!=got.get(key):
            return 'different signature for '+key

def dict_of_headers(text,pattern):
    result={}
    for m in re.finditer(r'^('+pattern+r'\b[^\n]*?)\s*:=',text,re.M):
        result[m[2]]=flat(m[1]) if m[2] not in result else 'duplicate'
    return result

def generate(src,out):
    files=render(src.read_text())
    problems=[]
    for name,data in files.items():
        p=out/(name+'.lean')
        if p.exists():
            problem=hand_problem(name,p.read_text(),data)
            if problem:
                problems.append(f'{p.name} {problem}')
    require(not problems,'; '.join(problems))
    out.mkdir(exist_ok=True,parents=True)
    for name,data in files.items():
        p=out/(name+'.lean')
        if name=='Pieces':
            p.write_text(data)
        elif not p.exists():
            with p.open('x') as f:
                f.write(data)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('memory',type=Path)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    try:
        generate(args.memory,args.out)
    except (ValueError,OSError) as e:
        parser.error(str(e))
