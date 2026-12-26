import subprocess, pathlib, re, collections
base=pathlib.Path(__file__).parent; repo=base/'repo'
r=subprocess.run(['lean','--run','checks/Closure.lean','.','--list'],cwd=repo,capture_output=True,text=True,check=True)
names=r.stdout.splitlines(); files=set(names); root='OAI/NumberTheory/BSD/WeakBSD.lean'
excluded=set()
for f in ('excluded_files.txt','shared_costs_files.txt'):
    excluded.update((base/f).read_text().splitlines())
lines={}; deps={}; callers=collections.Counter()
for f in names:
    s=(repo/f).read_text(); lines[f]=s.count('\n') + int(bool(s) and not s.endswith('\n'))
    # Match comments in segments, preserving newlines and nested block comments.
    token=re.compile(r"/-|-/|--[^\n]*")
    clean=[]; depth=0; pos=0
    for m in token.finditer(s):
        chunk=s[pos:m.start()]
        clean.append(re.sub(r"[^\n]", " ", chunk) if depth else chunk)
        t=m.group(); clean.append(" "*len(t))
        if t=='/-': depth+=1
        elif t=='-/' and depth: depth-=1
        pos=m.end()
    clean.append(re.sub(r"[^\n]", " ", s[pos:]) if depth else s[pos:])
    imports=re.findall(r'(?m)^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([\w.]+)',''.join(clean))
    deps[f]=[x.replace('.','/')+'.lean' for x in imports if x.replace('.','/')+'.lean' in files]
    callers.update(deps[f])
def reach(skip):
    seen=set(); todo=[root]
    while todo:
        n=todo.pop()
        if n==skip or n in seen: continue
        seen.add(n); todo.extend(deps[n])
    return seen
baseline=reach(None)
if baseline != files:
    raise SystemExit(f'Parser mismatch: closure={len(files)}, graph={len(baseline)} missing={list(files-baseline)[:5]}')
# A node is in the exclusive subtree of exactly its dominators.
idx={f:i for i,f in enumerate(names)}
parents={f:[] for f in names}
for f in names:
    for d in deps[f]: parents[d].append(f)
pending={f:len(parents[f]) for f in names}
queue=collections.deque([root]); dom={}; sums=[0]*len(names); counts=[0]*len(names); exclusions=[0]*len(names); allowed=[0]*len(names)
while queue:
    f=queue.popleft(); ps=parents[f]
    bits=(1<<idx[f])
    if ps:
        common=dom[ps[0]]
        for p in ps[1:]: common &= dom[p]
        bits |= common
    dom[f]=bits
    while bits:
        low=bits & -bits; i=low.bit_length()-1; bits-=low
        sums[i]+=lines[f]; counts[i]+=1; exclusions[i]+=int(f in excluded); allowed[i]+=lines[f] if f not in excluded else 0
    for d in deps[f]:
        pending[d]-=1
        if pending[d]==0: queue.append(d)
if len(dom)!=len(names): raise SystemExit(f'cycle or parse mismatch: {len(dom)} / {len(names)}')
results=[]
for f in names:
    i=idx[f]
    if f not in excluded and 1<=callers[f]<=3 and (sums[i]>=150 or lines[f]>=200):
        results.append((sums[i],counts[i],exclusions[i],lines[f],callers[f],f,allowed[i]))
for total,n,ex,l,c,f,allow in sorted(results,reverse=True)[:20]:
    print(f'{f}: callers={c} own_lines={l} exclusive_lines={total} exclusive_modules={n} excluded_modules={ex} allowed_exclusive_lines={allow}')
print("\nMid-sized exclusive subtrees:")
for total,n,ex,l,c,f,allow in sorted((r for r in results if 150 <= r[0] <= 700 and r[2] == 0 and r[4] == 1),reverse=True)[:70]:
    print(f'{f} callers={c} own_lines={l} exclusive_lines={total} modules={n}')
print("\nLarge standalone files:")
for f in sorted((f for f in names if f not in excluded and lines[f]>=200 and all(not x.startswith('OAI/') for x in deps[f])), key=lambda f:lines[f],reverse=True)[:40]:
    print(f'{lines[f]} lines callers={callers[f]} {f}')
print(r.stderr.strip())
print('Induction notice:', (repo/'OAI/NumberTheory/HeckeWeil/Flats/Induction.lean').read_text().splitlines()[0])
