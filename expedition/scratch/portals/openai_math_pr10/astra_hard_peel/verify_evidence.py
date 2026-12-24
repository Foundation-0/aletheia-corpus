"""Export source specifications and check report anchors. Run with the merge checkout as argv[1]."""
import gzip, hashlib, json, re, sys
from pathlib import Path
root = Path(sys.argv[1])
data = json.loads(Path("scan.json").read_text())
link = 'https://github.com/openai/math/blob/' + data['pr'] + '/'
paths = ['lean/ComparatorChallenges/' + s + '.lean' for s in
         ('BSD', 'ShaAV', 'ShaFiniteness', 'FunctionFieldBSD', 'TateDivisorsSurface')]
paths += ['lean/OAI/NumberTheory/' + s + '.lean' for s in
          ('EllipticRank/Statement', 'RankCircuits/Arithmetic', 'BSD/Statement',
           'BSD/RADCOM/HasOrder', 'BSD/Assembly', 'BSD/WeakBSD')]
def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

digests = {}
statuses = {}
with gzip.open('imports.tsv.gz','rt') as f:
    for line in f:
        k, path, digest, _ = line.split('\t')
        digests[path] = digest
        statuses[path] = k
        need(sha(root/path) == digest, path)
for p, meta in data['manuscripts'].items():
    need(sha(root/p) == meta['sha256'], p)
with open('SPECIFICATIONS.md','w') as out:
    print('# PR 10 source statements\n\nThe five challenge files contain six intentional placeholders. The next six files give the internal rank definitions and the two terminal conversions. Each code block preserves the original file including comments. The copied sources are covered by the [repository license](SOURCE_LICENSE.txt).\n',file=out)
    for p in paths:
        s=(root/p).read_text()
        print('## ['+p+']('+link+p+')\n\n```lean\n'+s.rstrip('\n')+'\n```\n',file=out)
Path('SOURCE_LICENSE.txt').write_bytes((root/'lean/LICENSE').read_bytes())

report=Path('HARD_PEEL_1K_REPORT.md').read_text()
n='lean/OAI/NumberTheory/'
prefixes={'C':'lean/ComparatorChallenges/', 'N':n,'E':n+'EllipticRank/','Rk':n+'RankCircuits/',
          'D':n+'BSD/RADCOM/','F':'lean/OAI/AlgebraicGeometry/FunctionFieldBSD/',
          'A':'lean/OAI/ArithmeticGeometry/FunctionField/'}
count=0
with open('SOURCE_LINKS.md','w') as out:
    print('# File and line lookup\n\nExplicitly prefixed Lean references in first appearance order. Shorthand references within a paragraph inherit the directory given there. This verifies file length and content hashes. Review the linked terms to check the interpretation.\n',file=out)
    refs=re.findall(r'`((?:N|E|C|D|Rk|F|A)/[\w/]+:[\d,–f]+)`',report)
    for ref in dict.fromkeys(refs):
        folder,rel=ref.split('/',1)
        stem,nums=rel.split(':')
        path=prefixes[folder]+stem+'.lean'
        lines=(root/path).read_text().splitlines()
        anchors=[]
        for interval in nums.split(','):
            lo,*hi=map(int,interval.rstrip('f').split('–'))
            need(0 < lo <= (hi or [lo])[0] <= len(lines),ref)
            suffix='#L'+str(lo)+('-L'+str(hi[0]) if hi else '')
            anchors.append('['+interval+']('+link+path+suffix+')')
        print('- `'+path+'` '+', '.join(anchors),file=out)
        count+=1
    print('\n## Manuscript equations\n\nExact LaTeX excerpts in report order, ignoring surrounding whitespace.\n',file=out)
    books={p:(root/p).read_text() for p in data['manuscripts'] if p.endswith('/build/main.tex')}
    quotes=re.findall(r'```tex\n(.*?)\n```',report,re.S)
    for i,q in enumerate(quotes,1):
        q=q.strip()
        places=[(p,s.count('\n',0,s.index(q))+1) for p,s in books.items() if q in s]
        need(places,q)
        for p,a in places:
            b=a+q.count('\n')
            print(f"{i}. [{p} lines {a}–{b}]({link}{p}#L{a}-L{b})",file=out)
print(f'Confirmed {len(digests)} Lean module hashes, {len(data["manuscripts"])} other file hashes, {count} explicit Lean references and {len(quotes)} TeX excerpts.')
with open('opaque.tsv','w') as file:
    for line in gzip.open('lean_index.tsv.gz','rt'):
        p,lin,k,name=line.strip().split('\t')
        if k!='opaque':continue
        i=int(lin)-1
        snippet=(root/p).read_text().splitlines()[i:i+12]
        j=next((k for k,l in enumerate(snippet) if ':=' in l),None)
        if name=='hyper' and p.endswith('/Shadow.lean'): label='comment'
        else:
            need(j is not None,(p,lin))
            label=str(i+j+1)
        print(statuses[p],p,lin,name,label,sep='\t',file=file)
headers=json.loads(Path('headers.json').read_text())
need(len(headers)==6 and all(x['match'] and x['header']==x['solution_header'] for x in headers.values()),'headers')
from collections import Counter
need(Counter(l.split('\t')[2] for l in Path('spec_blocks.tsv').read_text().splitlines()[1:])=={'same':142,'instance_name':3},'support blocks')
need('> '+Path('key.txt').read_text().strip() in report,'bare key')
need(len(Path('RECEIPT.md').read_text().splitlines())<=35,'receipt')
for f,num in [('transfer.log',9),('witt.log',5),('adapter.log',6)]:
    s=Path(f).read_text()
    need(s.count('depends on axioms: [propext, Classical.choice, Quot.sound]')==num and 'error:' not in s,f)
need(all(l.split()[0]==sha(Path('probe.json')) for l in Path('probe_hashes.txt').read_text().splitlines()),'probe hash')
print('Header, key, receipt, recorded Lean axiom lists and probe hashes agree.')
