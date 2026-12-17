import re,sys
from collections import deque
edges={}
for l in open(sys.argv[1]):
    m=re.match(r'  (0x[0-9a-f]+) (\S+)(?: -> (.*))?$',l.rstrip('\n'))
    if m: edges[m.group(2)]=set(m.group(3).split(', ')) if m.group(3) else set()
root='__wrap_secp256k1_ecdsa_sign'
cutpref=['_ZN4lean12task_manager']
cutn={'__stack_chk_fail','__fortify_fail','__libc_fatal'}
cute={('secp256k1_ecdsa_sign','__fprintf'),('secp256k1_ecdsa_sign','abort')}
cutn|=set(sys.argv[2:])
ok=lambda f: f not in cutn and not any(f.startswith(p) for p in cutpref)
par={root:None}; q=deque([root])
while q:
    f=q.popleft()
    for g in sorted(edges.get(f,())):
        if g not in par and ok(g) and (f,g) not in cute: par[g]=f; q.append(g)
for w in ['mmap','munmap','mprotect','madvise']:
    cs=[f for f in par if w in edges.get(f,()) and (f,w) not in cute]
    print(w, 'callers reachable:', cs)
    for c in cs:
        p=[];x=c
        while x: p.append(x); x=par[x]
        print('   ', ' -> '.join(reversed(p)))
