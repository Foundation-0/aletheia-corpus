"""Source-level checks over a full merge checkout. No environment or definitional equality claims."""
import json,re,sys
from pathlib import Path
root=Path(sys.argv[1])
def src(m):return root/'lean'/(m.replace('.','/')+'.lean')
def strip(t):
    out=[];i=0;depth=0
    tok=re.compile(r'/-|--[^\n]*|"(?:[^"\\]|\\.)*"')
    inside=re.compile(r'/-|-/')
    while i<len(t):
        a=(inside if depth else tok).search(t,i)
        j=a.start() if a else len(t)
        out.append(t[i:j] if not depth else '\n'*t.count('\n',i,j))
        if not a:break
        i=a.end()
        if a[0]=='/-':depth+=1
        elif a[0]=='-/':depth-=1
        else:out.append(' '+'\n'*a[0].count('\n'))
    return ''.join(out)
def hdr(p,name):
    t=strip(p.read_text())
    a=re.search(r'\btheorem\s+(?:\w+\.)*'+name+r'\b.*?:=(?=[ \t]*(?:by\b|\n))',t,re.S)
    if not a:raise ValueError(p)
    if name == 'birch_swinnerton_dyer' and 'Tendsto' not in a[0]:raise ValueError('truncated header')
    return re.sub(r'\s+',' ',a[0]),t.count('\n',0,a.start())+1
result={}
for n in ['BSD','FunctionFieldBSD','ShaAV','ShaFiniteness','TateDivisorsSurface']:
    j=json.loads(src('ComparatorChallenges.'+n).with_suffix('.json').read_text())
    for name in j['theorem_names']:
        a,l=hdr(src(j['challenge_module']),name.split('.')[-1])
        b,k=hdr(src(j['solution_module']),name.split('.')[-1])
        result[name]=dict(challenge=j['challenge_module'],solution=j['solution_module'],challenge_line=l,solution_line=k,match=a==b,header=a,solution_header=b,allowed=j['permitted_axioms'],nanoda=j['enable_nanoda'])
Path('headers.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print([(n,v['match']) for n,v in result.items()])
with open('tokens.tsv','w') as out:
    for p in sorted(set(l.split('\t')[1] for l in open('matches.tsv'))):
        for i,line in enumerate(strip((root/p).read_text()).splitlines(),1):
            if re.search(r'\b(sorry|axioms?|admit|unsafe|extern)\b|^\s*(?:public\s+|private\s+)?constants?\b',line):
                print(p,i,line.strip(),file=out,sep='\t')
pre='OAI.NumberTheory.BSD.RADCOM.Join.'
table={}
for p in sorted(src(pre[:-1]).with_suffix('').glob('Part*.lean')):
    t=p.read_text()
    matches=list(re.finditer(r'^public theorem '+re.escape(pre)+r'([\w.\']+)',t,re.M))
    for k,m in enumerate(matches):
        name=m[1].rstrip('.')
        body=t[m.end():matches[k+1].start() if k+1<len(matches) else len(t)].split(':=')[-1]
        refs=re.findall(r'@_root_\.([\w.\']+)',body)
        table[name]=(p.name,t.count('\n',0,m.start())+1,[r.rstrip('.') for r in refs])
seen=set();q=['MainStatement']
while q:
    n=q.pop()
    if n in seen:continue
    seen.add(n)
    if n not in table:print('unresolved',n);continue
    q.extend(r[len(pre):] for r in table[n][2] if r.startswith(pre))
with open('join.tsv','w') as out:
    print('reachable\tfile\tline\tJoin_suffix\texplicit_body_refs',file=out)
    for n,(p,l,rs) in table.items():print(int(n in seen),p,l,n,','.join(r.replace(pre,'Join.') for r in rs),sep='\t',file=out)
print('join',len(seen),len(table))

# Search for identical source blocks under whitespace/comment normalization.
# Mark local instances separately so that differences in instance names are visible.
def blocks(path):
    s=strip(path.read_text())
    starts=list(re.finditer(r'^[^\s]', s, re.M))
    for i,start in enumerate(starts):
        end=starts[i+1].start() if i+1<len(starts) else len(s)
        b=' '.join(s[start.start():end].split())
        b=re.sub(r'^(?:(?:private|protected|public) )+', '', b)
        m=re.match(r'^(?:(?:noncomputable|scoped|local) )*(def|abbrev|class|structure|instance|lemma)\b', b)
        if m: yield s.count('\n',0,start.start())+1,b
num=root/'lean/OAI/NumberTheory'
ag=root/'lean/OAI/ArithmeticGeometry/FunctionField'
sg=[num/'ShaCohomology.lean']
impl={'BSD':[num/'BSD/WeakBSD.lean'],
      'ShaAV':sg+[num/'ShaAV/Comparator.lean']+list((num/'ShaAV/Statement').rglob('*.lean')),
      'ShaFiniteness':sg+[num/'ShaFiniteness/Comparator.lean'],
      'TateDivisorsSurface':sorted(ag.glob('*.lean')),
      'FunctionFieldBSD':sorted(ag.glob('*.lean'))}
with open('spec_blocks.tsv','w') as out:
    print('challenge\tline\tmatch\tcandidate\tdeclaration',file=out)
    for n,files in impl.items():
        common={b:(str(p.relative_to(root)),j) for p in sorted(files) for j,b in blocks(p)}
        def anon(b):
            return re.sub(r'^(local|scoped) instance \w+ :',r'\1 instance :',b)
        names={anon(b):(p,j,b) for b,(p,j) in common.items()}
        for i,b in blocks(src('ComparatorChallenges.'+n)):
            path,j=common.get(b,('',0))
            result='same'
            if not path:
                path,j,original=names.get(anon(b),('',0,''))
                result='instance_name' if path else 'unmatched'
            print(n,i,result,path+':'+str(j) if path else '',b,sep='\t',file=out)

