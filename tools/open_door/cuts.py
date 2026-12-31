# SPDX-License-Identifier: Apache-2.0
"""Propose --cut options for `paths` and `memory` from the listing of a function (the .json file).

The line is a proposal. You may add more cuts. Give the same cuts to
paths and memory. The options go to standard output, the numbers of ways
to standard error. A proposal is never needed for a proof to be right.
"""
# Reads a listing of schema 2 in which every called function has a name. Counts ways as paths.segments does: a call and the
# instruction behind it are cuts by themselves. Takes the effects that the listing names as they are, without decoding anew.
import argparse
from collections import deque
import json
from pathlib import Path
import sys

LIMIT = 16
CALLER = {'sp','x0','x1',*(f'x{i}' for i in range(19,31))}
ARGS = {f'x{i}' for i in range(8)}

def require(ok,msg):
    if not ok:
        raise ValueError(msg+'; no proposal; choose cuts by hand, one in each loop')

class Listing:
    def __init__(self,d):
        require(d['schema']==2 and not d['gaps'] and not d.get('runs_on'),'the listing has gaps or comes from another version of `listing`')
        rows = self.rows = d['instructions']
        self.n = n = len(rows)
        require(n,'empty listing')
        calls = {c['index']:c['tail'] for c in d['calls']}
        require(len(calls)==len(d['calls']) and all(i in range(n) for i in calls),'invalid call inventory')
        self.calls = set(calls)
        self.auto = {0,*calls}
        self.next = []
        self.pred = [[] for _ in rows]
        for i,r in enumerate(rows):
            op = r['op']
            require(r['index']==i and op and isinstance(r['reads'],list) and isinstance(r['writes'],list)
                    and all(isinstance(r[k],bool) for k in ('reads_flags','writes_flags')),f'{i}: missing effects')
            if i in calls:
                require(calls[i] == (op in ('jump','br')) and op in ('jump','br','bl','blr'),f'{i}: call kind')
                if calls[i]:
                    ts = []
                else:
                    require(i+1<n and i+1 in r['next'],f'{i}: missing call return')
                    ts = [i+1]
                    self.auto.add(i+1)
            else:
                require(op not in ('bl','blr','br'),f'{i}: unresolved call or indirect jump')
                ts = list(dict.fromkeys(r['next']))
                require((op=='ret') == (not ts) and all(isinstance(t,int) and 0<=t<n for t in ts),f'{i}: invalid exit')
            self.next.append(ts)
            for t in ts:
                self.pred[t].append(i)
        self.reach = set()
        todo = list(self.auto)
        while todo:
            i = todo.pop()
            if i not in self.reach:
                self.reach.add(i)
                todo.extend(self.next[i])
        self.unsafe = self.hazards()
        for i in sorted(self.auto):
            require(i not in self.unsafe,f'implicit cut {i}: {self.unsafe.get(i)}')

    def hazards(self):
        # Backwards union of reads before overwrites, including branches
        # and back edges. Track pending MOVK writes back to their definitions.
        live = [set() for _ in self.rows]
        partial = [set() for _ in self.rows]
        todo = deque(sorted(self.reach,reverse=True))
        while todo:
            i = todo.popleft()
            r = self.rows[i]
            out = set().union(*(live[t] for t in self.next[i])) if self.next[i] else CALLER
            writes = set(r['writes'])
            before = set(r['reads']) | (out-(writes | ({'flags'} if r['writes_flags'] else set())))
            if r['reads_flags']: before.add('flags')
            if i in self.calls: before |= ARGS
            need = set().union(*(partial[t] for t in self.next[i])) - writes
            if r['op']=='movk': need |= writes
            if before!=live[i] or need!=partial[i]:
                live[i],partial[i] = before,need
                todo.extend(self.pred[i])
        # An implicit boundary cannot be moved. Check flags and MOVK there
        # but only exclude live page bases at author-selected boundaries.
        # ADR already forms a whole address. A page is carried by copies,
        # but ADD with the low offset completes the destination. A load
        # supplies data, leaving any separately reused page base live.
        held = [set() for _ in self.rows]
        todo = deque(sorted(self.reach))
        while todo:
            i = todo.popleft()
            r = self.rows[i]
            writes = set(r['writes'])
            after = held[i] - writes
            mem = r['data']
            if mem:
                if mem['base'] in held[i] and mem['base_moves_by']:
                    after.add(mem['base'])
            elif r['op']=='adrp':
                after |= writes
            elif (r['op']!='addImm' or (r.get('fields') or [0])[-1]) and held[i].intersection(r['reads']):
                after |= writes
            for t in self.next[i]:
                if not after<=held[t]:
                    held[t] |= after
                    todo.append(t)
        bad = {}
        for i in self.reach:
            if 'flags' in live[i]: bad[i]='live flags'
            elif partial[i] or self.rows[i]['op']=='movk': bad[i]='partial constant'
            elif i not in self.auto and held[i]&live[i]: bad[i]='live address between ADRP and its use'
        return bad

    def counts(self,extra,expanded=False):
        # Remove edges into cuts and evaluate path counts from sinks up.
        # No cycle can remain. Saturation avoids huge integers on bad inputs.
        cuts = ({0} if expanded else self.auto) | extra
        left = {i:sum(t not in cuts for t in self.next[i]) for i in self.reach}
        todo = [i for i in left if not left[i]]
        ways = {}
        while todo:
            i = todo.pop()
            ways[i] = min(LIMIT+1,sum(1 if t in cuts else ways[t] for t in self.next[i]) or 1)
            if i not in cuts:
                for p in self.pred[i]:
                    if p in left:
                        left[p]-=1
                        if not left[p]: todo.append(p)
        if len(ways)!=len(left): return None
        return {i:ways[i] for i in (cuts if expanded else cuts-self.calls)}

    def fits(self,extra):
        for expanded in (False,True):
            w = self.counts(extra,expanded)
            if w is None or max(w.values(),default=0)>LIMIT: return False
            if not self.calls: break
        return True

    def validate(self,extra,*,final=True):
        for i in sorted(extra):
            require(i in self.reach and i not in self.auto,f'{i}: implicit or unreachable')
            require(i not in self.unsafe,f'{i}: {self.unsafe.get(i)}')
        w = self.counts(extra)
        require(w is not None,'cycle without a safe cut')
        for i,count in w.items():
            require(count<=LIMIT,f'{i}: more than {LIMIT} ways')
        if final:
            require(sum(w.values())<=400,'more than 400 ways in the function; split the function or try other cuts')
        if self.calls:
            more = self.counts(extra,True)
            require(more is not None,'cycle through hidden call sites')
            for i,count in more.items():
                require(count<=LIMIT,f'{i}: more than {LIMIT} ways after expanding calls')
        return w

    def long_runs(self,extra,safe):
        # As in cut_long.more, keep stretches near 100 instructions. Include
        # only consecutive instructions with no side entrance or exit.
        stops = self.auto | extra | {self.n}
        for i in self.reach:
            if self.next[i]!=[i+1] or i in self.calls:
                stops.update((i,i+1,*self.next[i]))
        ends = sorted(stops)
        for a,b in zip(ends,ends[1:]):
            if a not in self.reach or b-a<=150: continue
            pieces = (b-a+99)//100
            for k in range(1,pieces):
                aim = a+round(k*(b-a)/pieces)
                fit = [i for i in range(aim-20,aim+21) if a<i<b and i in safe]
                if fit: yield min(fit,key=lambda i:(abs(aim-i),i))

    def heads(self):
        # Keep DFS loop heads in preference to other joins.
        heads = set()
        state = [0]*self.n
        for root in sorted(self.auto):
            if state[root]: continue
            stack = [(root,iter(self.next[root]))]
            state[root] = 1
            while stack:
                i,edges = stack[-1]
                for t in edges:
                    if state[t]==1: heads.add(t)
                    elif not state[t]:
                        stack.append((t,iter(self.next[t])))
                        state[t]=1
                        break
                else:
                    state[i]=2
                    stack.pop()
        return heads

    def propose(self):
        safe = self.reach-self.auto-self.unsafe.keys()
        joins = {i for i in safe if len(self.pred[i])>1}
        # Each reachable cycle away from entry has a join. A join can be
        # unsafe. In that case try all legal points, then prune. Adding cuts
        # never increases the maximum count (each new suffix occurred before).
        extra = joins.copy()
        if not self.fits(extra):
            extra = safe.copy()
            self.validate(extra,final=False)
        heads = self.heads()
        for i in sorted(extra,key=lambda i:(i in heads,i in joins,i)):
            if self.fits(extra-{i}):
                extra.remove(i)
        extra.update(self.long_runs(extra,safe))
        self.validate(extra)
        return extra

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('listing',type=Path)
    a = p.parse_args()
    try:
        graph = Listing(json.loads(a.listing.read_text()))
        chosen = graph.propose()
        counts = graph.validate(chosen)
    except (ValueError,KeyError,TypeError,OSError,AttributeError,IndexError) as e:
        msg=str(e)
        p.error(msg if 'no proposal' in msg else msg+': this is not a listing that cuts can read. Write it anew with python3 -B -m tools.open_door.listing --elf F --function NAME --out DIR')
    print(' '.join(f'--cut {i}' for i in sorted(chosen)))
    print(f'{len(chosen)} proposed, {sum(counts.values())} ways, maximum {max(counts.values(),default=0)}',file=sys.stderr)

if __name__=='__main__':
    main()
