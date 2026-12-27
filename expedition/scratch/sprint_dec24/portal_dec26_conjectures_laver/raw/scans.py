import pathlib,subprocess as sp,collections,re,json,io,zipfile
from pathlib import Path
d=Path('deliverable/portal')
def git(*a):
 return sp.check_output(['git','-C','raw/'+k,*a])
def batch(ids):
 proc=sp.Popen(['git','-C','raw/'+k,'cat-file','--batch'],stdin=sp.PIPE,stdout=sp.PIPE)
 for sha in ids:
  proc.stdin.write((sha+'\n').encode());proc.stdin.flush()
  line=proc.stdout.readline().split()
  if len(line)!=3:raise RuntimeError(line)
  data=proc.stdout.read(int(line[2]));proc.stdout.read(1)
  yield sha,data
 proc.stdin.close();proc.wait();proc.stdout.close()
for k in ['mira','sc','fc']:
 if k=='mira':
  names={l.split(' ',1)[0]:l.split(' ',1)[1] for l in git('rev-list','--objects','--all').decode().splitlines() if ' ' in l}
  counts=collections.Counter()
  with (d/'mira_hits.tsv').open('w') as out:
   for sha,bb in batch(names):
    fn=names[sha]
    if b'\x00' in bb[:4096] and not fn.endswith(('.lean','.tex','.md')):continue
    counts[Path(fn).suffix]+=1
    hits=re.findall(rb'(?im)^.*?(?:\blaver\b|lavertable|laver_table|ordinary laver|coherent binary masks?|maximal.mask partition|full second.order arithmetic in the ordinary|dr.pal).*$',bb)
    if hits:print(sha,fn,len(hits),hits[0].decode(errors='replace')[:170],sep='\t',file=out)
  print('mira',sum(counts.values()),counts.most_common(12),flush=True)
 else:
  ids=Path('raw/live/'+k+'.objects').read_text().splitlines()
  with (d/(k+'_blob_scan.tsv')).open('w') as out:
   for sha,bb in batch(ids):
    text=bb.decode(errors='replace')
    marks=[text.count(x) for x in ('research open','research solved','sorry','native_decide','axiom ','answer(')]
    titles=re.findall(r'(?m)^(?:# |(?:noncomputable )?(?:theorem|lemma|def) )([^\n]{1,180})',text)
    print(sha,len(bb),*marks,' | '.join(titles[:4]).replace('\t',' '),file=out,sep='\t')
 if k=='sc':
  with (d/'sc_results.md').open('w') as f:
   for path in git('diff','--name-only','--diff-filter=A','e0a95d728','HEAD','--','results').decode().splitlines():
    if not path.endswith(('README.md','FORMALIZATION.md','ROUNDS.md')):continue
    a=Path('raw/sc')/path
    base=a.parent
    proof=next((p for p in (base/'PROOF.md',base/'proof.md') if p.exists()),None)
    print('## ['+path+'](https://github.com/1337isnot1337/solved-conjectures/blob/71c3345fe29f46745f264ee48e197e57b29719df/'+path+')\n',file=f)
    txt=a.read_text()
    print(txt.split('<details>')[0].replace('\n#','\n###').replace('# ','#### ',1),file=f)
    if proof and path.endswith('README.md'):
     print('\n**Proof map**\n',file=f)
     print(' → '.join(line.strip('# ') for line in proof.read_text().splitlines() if line.startswith('## ')),file=f)
    print('\n---\n',file=f)
 if k=='fc':
  with (d/'fc_open.tsv').open('w') as f:
   for path in sorted(Path('raw/fc/FormalConjectures').rglob('*.lean')):
    s=path.read_text()
    for mat in re.finditer(r'@\[category research open[^\]]*?\]\s*(?:noncomputable )?(?:theorem|def|lemma)\s+([^\s:(]+)',s):
     print(path.relative_to('raw/fc'),s.count('\n',0,mat.start())+1,mat[1],sep='\t',file=f)
