import re,os
S=os.environ['S']
for n in ('README.md','FINDINGS.md','ASYNC_VLSI_INTERCONNECT_THEOREMS.md'):
    L=open(S+'/'+n).read().split('\n'); out=[]; item=re.compile(r'(\d+\.|-) ')
    for i,l in enumerate(L):
        if out and item.match(l) and out[-1].strip() and not out[-1].startswith('#'): out.append('')
        elif out and l.startswith('**') and out[-1].strip() and not out[-1].startswith('|'): out.append('')
        out.append(l)
    open(S+'/'+n,'w').write('\n'.join(out))
