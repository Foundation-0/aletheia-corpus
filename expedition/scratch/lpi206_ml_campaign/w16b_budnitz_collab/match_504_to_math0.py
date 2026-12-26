#!/usr/bin/env python3
"""Deterministic candidate index; keyword overlaps are leads, not proof of mathematical equivalence."""
import json, math, re, subprocess
from collections import Counter, defaultdict
from pathlib import Path

ROOT=Path(__file__).resolve().parents[3]
OUT=Path(__file__).resolve().parent
catalog=json.loads((ROOT/'scratch/lpi206_ml_campaign/w15b_portals/budnitz_catalog.json').read_text())
entries=json.loads((ROOT/'scratch/lpi206_ml_campaign/w15b_portals/budnitz_entries.json').read_text())
if len(catalog)!=504 or len({x['url'] for x in catalog})!=504: raise ValueError('expected 504 unique manuscripts')
entry_paths={e[0].rstrip('/') for e in entries if isinstance(e,list) and len(e)>=3}
missing=[x['url'] for x in catalog if '/mathematics/'+x['url'].rstrip('/').split('/')[-1] not in entry_paths]
if missing: raise ValueError('catalog entry missing from entries: '+repr(missing))
stop=set('the and for with from that this are not all any its into their than each every such have has was were over under also proof gives using show shown can two one new exact general finite results result problem mathematics theorem lean based study package project'.split())
def tokens(s): return [x for x in re.findall(r'[a-z][a-z0-9]{3,}',s.lower()) if x not in stop]
repos={}; units=[]
for name in ('math0','continuum','quotient-lp'):
    path=ROOT/'repos'/name
    if not (path/'.git').exists(): continue
    def git(*args): return subprocess.check_output(['git','-C',str(path),*args])
    try:
        sha=git('rev-parse','origin/main').decode().strip()
        paths=git('ls-tree','-r','--name-only','origin/main').decode().splitlines()
    except subprocess.CalledProcessError: continue
    repos[name]={'ref':'origin/main','sha':sha,'paths':len(paths),'live_head_verified':'not checked by script'}
    groups=defaultdict(list)
    for p in paths:
        parts=p.split('/')
        if parts[0] not in ('packages','projects','studies','certs') or len(parts)<3: continue
        depth=3 if parts[0]=='certs' else 2
        if len(parts)<=depth: continue
        groups['/'.join(parts[:depth])].append(p)
    selected=[]
    for group, ps in sorted(groups.items()):
        chosen=[p for p in ps if p.lower().endswith(('/readme.md','/theorems.md','/theorems_and_peel.md')) or p.endswith('.lean')]
        selected.extend((group,p) for p in chosen)
    proc=subprocess.Popen(['git','-C',str(path),'cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    data=defaultdict(list); theorem_counts=Counter()
    for group,p in selected:
        proc.stdin.write(('origin/main:'+p+'\n').encode()); proc.stdin.flush()
        header=proc.stdout.readline().decode().rstrip().split()
        if len(header)!=3 or header[1]!='blob': raise RuntimeError('git batch error '+p)
        size=int(header[2]); raw=proc.stdout.read(size); proc.stdout.read(1)
        if size>2_000_000: continue
        s=raw.decode('utf8','replace')
        if p.endswith('.lean'):
            lines=[line.strip() for line in s.splitlines() if re.search(r'\b(theorem|lemma|def)\s+',line)]
            theorem_counts[group]+=len(lines); s=' '.join(lines)
        data[group].append(s[:100000])
    proc.stdin.close(); proc.wait()
    for group,ps in sorted(groups.items()):
        text=group.replace('-',' ')+' '+' '.join(data[group])
        units.append({'repo':name,'path':group,'files':len(ps),'declarations':theorem_counts[group],'tokens':Counter(tokens(text))})
N=len(units); df=Counter()
for u in units: df.update(u['tokens'].keys())
results=[]
for p in catalog:
    ts=Counter(tokens(p['title']+' '+p['description']))
    scored=[]
    for u in units:
        shared=ts.keys() & u['tokens'].keys()
        terms=sorted(((round(math.log((N+1)/(df[t]+1)),4),t) for t in shared),reverse=True)
        score=sum(v for v,t in terms)
        if score>0: scored.append({'repo':u['repo'],'path':u['path'],'score':round(score,4),'shared_terms':[t for _,t in terms[:12]],'status':'FALSE_BEDROCK_SUSPECT: lexical overlap only; needs operator and PDF audit'})
    scored.sort(key=lambda x:(-x['score'],x['repo'],x['path']))
    results.append({'url':p['url'],'title':p['title'],'description':p['description'],'candidates':scored[:5]})
summary={'method':'TF-IDF-like shared vocabulary over catalog title/description and origin/main package paths, READMEs, theorem/lemma/def lines; candidate generation only','repositories':repos,'entry_count':len(entries),'catalog_count':len(catalog),'package_count':len(units),'packages':[{'repo':u['repo'],'path':u['path'],'files':u['files'],'lean_declarations':u['declarations']} for u in units],'papers':results}
(OUT/'cross_index.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps({'manuscripts':len(results),'repositories':repos,'packages':len(units),'output':'cross_index.json'},sort_keys=True))
