# independent: own namespace parser, own axiom file, own reading of the reports
import re, sys, subprocess, pathlib, collections
root=pathlib.Path(sys.argv[1]); out=pathlib.Path(sys.argv[2])
names=[]
for f in sorted(root.rglob('*.lean')):
    if '.lake' in f.parts or f.name=='lakefile.lean': continue
    text=re.sub(r'/-.*?-/',lambda m:'\n'*m[0].count('\n'),f.read_text(),flags=re.S)
    stack=[]
    for n,line in enumerate(text.splitlines(),1):
        line=line.split('--')[0]
        m=re.match(r'\s*namespace\s+(\S+)',line)
        if m: stack.append(('n',m[1])); continue
        m=re.match(r'\s*(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$',line)
        if m: stack.append(('s',m[1])); continue
        if re.match(r'\s*end(\s+\S+)?\s*$',line): stack.pop(); continue
        m=re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:private |protected )?(?:theorem|lemma)\s+(\S+)',line)
        if m: names.append(('.'.join([x for k,x in stack if k=='n']+[m[1]]),f.relative_to(root),n))
    if stack: sys.exit(f"unbalanced {f} {stack}")
out.write_text('import EqTransport\nset_option format.width 100000\n'+''.join(f'#print axioms {n}\n' for n,_,_ in names))
r=subprocess.run(['lake','env','lean',str(out)],cwd=root,capture_output=True,text=True)
rep=[l for l in r.stdout.splitlines() if l.startswith("'")]
c=collections.Counter(); free=[]
for l in rep:
    if 'does not depend on any axioms' in l: c['none']+=1; free.append(l.split("'")[1])
    else: c[re.search(r'\[(.*)\]',l)[1]]+=1
print('exit',r.returncode,'theorems parsed',len(names),'unique',len({n for n,_,_ in names}),'reports',len(rep),'other lines',len(r.stdout.splitlines())-len(rep))
print(dict(c)); print('axiom-free:',free); print('sorryAx' in r.stdout)
