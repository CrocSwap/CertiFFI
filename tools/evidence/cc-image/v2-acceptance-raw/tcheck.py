# (T): from each residue entry, is any function holding an ALLOWED nr-64 svc call-reachable?
import re,sys
edges={}
for l in open(sys.argv[1]):
    m=re.match(r'  (0x[0-9a-f]+) (\S+)(?: -> (.*))?$',l.rstrip('\n'))
    if m: edges[m.group(2)]=set(m.group(3).split(', ')) if m.group(3) else set()
TARGET={'v1_finish'}
E={'N1':'__libc_fatal','N2':'__libc_assert_fail','N3':'lean_internal_panic',
   'N4':'__abort_message','N5':'_ZN4leanL15lean_panic_implEPKcmb',
   'site1 fprintf':'__fprintf','site1 abort':'abort',
   'site2 stack_chk':'__stack_chk_fail','site2 fortify':'__fortify_fail'}
print('v1_finish callers:',sorted(f for f,c in edges.items() if 'v1_finish' in c))
for k,f in E.items():
    assert f in edges, f
    seen,todo=set(),[f]
    while todo:
        g=todo.pop()
        if g in seen: continue
        seen.add(g); todo+=list(edges.get(g,()))
    hit=sorted(seen&TARGET)
    print(f'{k:16} {f}: reach {len(seen):4} functions; nr-64 holder reachable: {hit or "no"}')
