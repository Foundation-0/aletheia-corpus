#!/usr/bin/env python3
"""Offline META10 census. Freeze explicitly. Default verifies live evidence.
--pinned recomputes the original source set, ignoring later arrivals.
No study program is imported, and no nonstandard package is required.
"""
import argparse
import ast
from base64 import b64encode, b64decode
from collections import Counter, defaultdict, deque
import csv
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import io
import json
from math import comb
import os
from pathlib import Path
import re
import resource
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CART = Path.home() / 'Projects/expedition/cartography'
os.environ.update(OMP_NUM_THREADS='1', CUDA_VISIBLE_DEVICES='')
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
limit = 512 * 1024**2
soft, hard = resource.getrlimit(resource.RLIMIT_AS)
resource.setrlimit(resource.RLIMIT_AS, (min([limit] + [v for v in (soft,hard) if v >= 0]), hard))
TAG = re.compile(r'\b(N0|N1|N2|OBSTRUCTION)\b')
HEX = re.compile(r'(?<![\da-fA-F])[a-fA-F0-9]{64}(?![\da-fA-F])')
STUDY = re.compile(r'^(cloud_u|cloud_c|door|meta)(\d+[a-z]?)(?:_|$)')
def need(flag, what):
    if not flag:
        raise ValueError(what)
def bad(x):
    raise ValueError('non-integral literal '+x)
def parse(b):
    return json.loads(b, parse_float=bad, parse_constant=bad)
def enc(obj):
    return (json.dumps(obj, sort_keys=True, ensure_ascii=False, indent=2)+'\n').encode()
def digest(b):
    return sha256(b).hexdigest()
def hashed(p):
    with p.open('rb') as h:
        return sha256_file(h)
def sha256_file(h):
    s=sha256()
    for block in iter(lambda:h.read(524288),b''):
        s.update(block)
    return s.hexdigest()
def tsv(header, rows):
    s=io.StringIO()
    w=csv.writer(s,delimiter='\t',lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    return s.getvalue().encode()
def key(directory):
    m=STUDY.match(directory)
    if not m:return directory
    if directory=='door58_cohn_elkies_kannan':return 'D58-alt'
    return {'meta':'M','door':'D','cloud_u':'U','cloud_c':'C'}[m[1]]+m[2]
def order(s):
    return (s[0],int(''.join(re.findall('[0-9]',s)) or '0'),s)
def canonical(p):
    if p.name in ('body.md','receipt.md','ending.md') and p.parts[0].startswith('door29_') and p.parts[1]=='.work':return True
    return len(p.parts)==2 and bool(re.search(r'(?i)^(?:cloud_[uc]|door|meta)\d+.*(?:report|blueprint).*\.md$',p.name))
def discover():
    kinds={}
    for root,dirs,files in os.walk(ROOT,followlinks=False,onerror=lambda e: fail_io(e)):
        base=Path(root)
        if base==ROOT:dirs.remove(HERE.name)
        for f in files:
            low=f.lower()
            kind=None
            if low.endswith('.lean'): kind='lean'
            elif low=='sha256sums':kind='manifest'
            elif low=='r4.txt':kind='r4'
            elif low.endswith(('.md','.txt','.rst','.pdf','.html','.htm')) and 'report' in low:kind='report-other'
            elif low.endswith(('.txt','.md','.log','.json','.csv','.tsv','.sha256','.exit')) and ('receipt' in low or 'r4' in low or low in ('lean.txt','lean_index.md','stage1_verdict.json','lean.sha256','axioms.log','leanchecker.tsv','axioms.exit','build.exit','default.txt','base.log','verify_door43_laver.ib.txt','exact.json','status.csv','verify.txt','wave_sync_dec29_1730z_receipt.md') or (base.name=='verification' and low in ('audit.json','optimized.txt','warnings.txt','warnings.log','optimized.log'))):kind='receipt'
            elif low.endswith(('.csv','.tsv')) and re.search(r'compar|scorecard|^claims|^summary|all_table|improvements|^bounds|^equalities|^frontier|^inventory|^results',low):kind='table'
            elif base.name in ('receipts','verification','r4') and low.endswith(('.log','.txt','.rc','.json','.tsv','.jsonl','.out','.csv')):kind='receipt'
            elif (base.parent==ROOT and (low in ('replay.txt','warnings.txt','optimized.txt','trial.txt') or re.fullmatch(r'verification\d+\.txt',low))):kind='receipt'
            elif low.endswith('.md') and ('blueprint' in low or (base.name=='.work' and f in ('body.md','receipt.md','ending.md'))):kind='note'
            else:continue
            rel=(base/f).relative_to(ROOT)
            if canonical(rel):kind='report'
            if len(rel.parts)==1 and kind not in ('r4','manifest','lean','report-other','receipt'):continue
            kinds[str(rel)]=kind
    return kinds
def fail_io(e):
    raise e

# Count explicit declaration heads, never references in block comments or #print commands.
tokens=re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
head=re.compile(r"(?m)^[ \t]*(?:@\[[^\n]*?\]\s*)*(?:(?:private|noncomputable|partial|unsafe|protected|public|scoped|local|nonrec)\s+)*(theorem|lemma|def|abbrev|instance|class|structure|inductive|axiom|opaque|example)\b")
def declarations(text):
    level=0
    i=0
    parts=[]
    while i<len(text):
        if level:
            m=marker.search(text,i)
        else:m=tokens.search(text,i)
        if m is None:
            if not level:parts.append(text[i:])
            break
        if not level:parts.append(text[i:m.start()])
        else:parts.append('\n'*text.count('\n',i,m.start()))
        if m[0]=='/-':level+=1
        elif m[0]=='-/' and level:level-=1
        parts.append(' '+('\n'*m[0].count('\n')))
        i=m.end()
    cleaned=''.join(parts)
    return Counter(head.findall(cleaned)),len(re.findall(r'\b(?:admit|sorry|native_decide)\b',cleaned)),level
marker=re.compile(r'/-|-/')
def source_scope(p):
    return (len(p.parts)==2 and STUDY.match(p.parts[0]) and p.name not in ('Probe.lean','Check.lean')) or (p.parts[0].startswith('door29_') and p.parts[1]=='lean_project')

class Audit:
    def __init__(self, kinds, frozen=None):
        self.kinds=kinds
        self.frozen=frozen
        self.recent={}
        self.sources={}
        self.documents=defaultdict(list)
        self.report={}
        self.where={key(d.name):d for d in ROOT.iterdir() if d.is_dir() and d!=HERE and STUDY.match(d.name)}
        self.info={}
        self.evidence=[]
        self.references=[]
        self.lean=[]
        self.embedded=[]
        self.manifest=[]
        self.mutations=[]
        self.obstructions=[]
        self.claims=[]
        self.counts=defaultdict(Counter)
        self.checked={}
    def read(self,p,kind='aux'):
        name=str(p.relative_to(ROOT))
        base=name.split('/')[0]
        # A live freeze never consumes an earlier snapshot. Preserve unstable evidence
        # from the newer waves and empty placeholders before their producers update them.
        volatile=(base.startswith(('meta0','door76_','door77_','door78_','door79_','door80_','cloud_c')) or
                  (base.startswith('cloud_u') and self.kinds.get(name)=='report' and key(base) not in ('U7','U16')))
        if volatile:
            if name not in self.recent:
                b=p.read_bytes() if self.frozen is None else b64decode(self.frozen[name],validate=True)
                self.recent[name]=b64encode(b).decode()
            else:b=b64decode(self.recent[name])
        else:b=p.read_bytes()
        self.sources[name]=[self.kinds.get(name,kind),len(b),digest(b)]
        return b
    def path(self,i,rel):
        if rel=='@':return ROOT/self.report[i]
        return self.where[i]/rel
    def doc(self,i,rel):
        return self.read(self.path(i,rel)).decode()
    def rows(self,i,rel):
        return csv.DictReader(io.StringIO(self.doc(i,rel)),delimiter='\t' if rel.endswith('.tsv') else ',')
    def inspect(self):
        cache={}
        for name,kind in sorted(self.kinds.items()):
            p=ROOT/name
            part=Path(name)
            i=key(part.parts[0])
            b=self.read(p)
            if kind=='manifest' or (i=='D29' and p.name=='lean.sha256'):
                for ln,line in enumerate(b.decode().splitlines(),1):
                    m=re.fullmatch(r'([0-9a-fA-F]{64}) [ *](.+)',line)
                    need(m is not None, (name,ln,'manifest syntax'))
                    root=p.parent if kind=='manifest' else self.where[i]
                    target=root/m[2]
                    need(not Path(m[2]).is_absolute() and '..' not in Path(m[2]).parts,'unsafe target')
                    if target not in cache:
                        cache[target]=hashed(target) if target.is_file() else 'MISSING'
                    actual=cache[target]
                    status=('OK' if actual==m[1].lower() else 'MISSING' if actual=='MISSING' else 'MISMATCH')
                    self.manifest.append([name,ln,str(target.relative_to(ROOT)),m[1],actual,status])
                continue
            if kind=='lean':
                c,holes,depth=declarations(b.decode())
                scope='delivery' if source_scope(part) else 'context'
                self.lean.append([name,scope,digest(b),c.total(),c['theorem'],c['lemma'],holes,depth,json.dumps(c,sort_keys=True)])
                self.counts[i]['raw_thm']+=c['theorem']
                if scope=='delivery':
                    self.counts[i]['files']+=1
                    self.counts[i]['thm']+=c['theorem']
                    self.counts[i]['heads']+=c.total()
                continue
            if kind not in ('report','report-other','r4','receipt'):continue
            if p.suffix=='.pdf':continue
            lines=b.decode('utf-8','replace').splitlines()
            if kind=='report':
                self.documents[i].append(name)
                if p.name not in ('ending.md','receipt.md'):
                    need(i not in self.report,'multiple primary reports '+i)
                    self.report[i]=name
                text=b.decode('utf-8','replace')
                for block in re.finditer(r'(?mi)^[ \t]*\x60{3}(lean4?|python3?)[ \t]*\n(.*?)^\x60{3}[ \t]*$',text,re.S):
                    language,raw=block.groups()
                    count,flags,depth=declarations(raw) if language.lower().startswith('lean') else (Counter(),0,0)
                    self.embedded.append([i,name,text.count('\n',0,block.start())+1,language,digest(raw.encode()),count.total(),count['theorem'],count['lemma'],flags,depth])
                    self.counts[i]['embedded_theorem']+=count['theorem']
            for ln,line in enumerate(lines,1):
                if kind in ('report','receipt','r4'):
                    self.references.extend((name,ln,d) for d in HEX.findall(line))
                if kind=='report':
                    labels=TAG.findall(line)
                    self.counts[i].update(labels)
                    group=[]
                    if ln<=20:group.append('opening')
                    if line.lstrip().startswith('|'):group.append('table')
                    if line.startswith('#'):group.append('section')
                    if re.search(r'(?i)verif|mutation|receipt|\bLean\b|prior|R4\b|rejected|compar|baseline|adversarial|novelty|verdict',line):group.append('audit')
                    if labels:group+=labels
                    if group and line.strip():
                        self.evidence.append([i,name,ln,','.join(group),digest(line.encode()),line[:260]])
                    if 'OBSTRUCTION' in labels:
                        # Exclude explicit legends, headers, restated summaries and one
                        # source mismatch from the count of scoped mathematical claims.
                        exceptions={('D63',5):'legend',('D64',5):'legend',('D64',35):'citation',
                            ('D65',5):'legend',('D66',15):'legend',('D68',9):'restatement',
                            ('D69',16):'legend',('D70',5):'legend',('D73',15):'table heading',
                            ('D80',9):'legend',('M01',23):'legend'}
                        role=exceptions.get((i,ln),'claim block')
                        self.counts[i]['obstruction_blocks']+=int(role=='claim block')
                        self.obstructions.append([i,name,ln,labels.count('OBSTRUCTION'),role,line[:380]])
                elif kind=='report-other':
                    self.counts[i]['other_report_lines']+=1
                    self.counts[i]['other_tag_tokens']+=len(TAG.findall(line))
                elif len(part.parts)<=3 and ln<=2000 and re.search(r'(?i)rejected|mutation|corrupt|PASS|KILL|leanchecker|axiom|pull/|uncompiled|compiled|/3\b',line):
                    self.evidence.append([i,name,ln,kind,digest(line.encode()),line[:260]])
        for i,name in self.report.items():
            body=self.doc(i,'@')
            state='complete' if body.strip() else 'empty'
            if i=='U2' and 'retained conversation summary' in body:state='partial'
            if i=='U9' and body.startswith('I can’t'):state='declined'
            self.info[i]=state
        for i in sorted(self.where):
            if i not in self.info:self.info[i]='no-report'
        for n in ('UNLOCK_FRONTIER','PI_IDEAS_LEDGER'):
            p=CART/(n+'.md')
            lines=p.read_bytes().splitlines(keepends=True)
            start=len(lines)-200 if n.startswith('PI') else 0
            b=b''.join(lines[start:])
            self.sources['cartography/'+p.name]=['lines %d-%d'%(start+1,len(lines)),len(b),digest(b)]
            for j,line in enumerate(lines[start:],start+1):
                text=line.decode().strip()
                if text.startswith('#') or 'LPI-' in text or 'QldpcHook' in text:
                    self.evidence.append(['PI',p.name,j,'context',digest(line),text[:210]])
        self.checked['manifests']=dict(Counter(r[-1] for r in self.manifest))
        self.checked['unique_targets']=len(cache)
    def win(self,i,src,ln,tag,metric,k,old,new,direction='min'):
        need((new<old if direction=='min' else new>old),(i,ln,metric,k,old,new))
        self.claims.append([i,tag,metric,k,old,new,direction,str(self.path(i,src).relative_to(ROOT)),ln])
        self.counts[i]['strict_'+tag]+=1
    def table_checks(self):
        cells={}
        for i in ['D39','D44','D49']:
            src='certificates/claims.csv'
            for ln,r in enumerate(self.rows(i,src),2):
                k=tuple(int(r.get(f,3)) for f in ('q','n','d'))
                need(k not in cells,k)
                before,after,lower=[int(r[a]) for a in (('old_k_upper','proved_k_upper','k_lower') if i=='D39' else ('upper','proved','lower'))]
                need(lower<=after<before and r['tag'] in ('N0','N1'),k)
                prior=int(r.get('prior',before))
                if i!='D39':need((after<prior)==(r['tag']=='N1'),k)
                cells[k]=(after,r['tag'])
                self.counts[i]['grassl']+=1
                if after==lower:self.counts[i]['closed_'+r['tag']]+=1
                if r['tag']=='N1':
                    self.win(i,src,ln,'N1','k decrease vs '+('Grassl, tag screened by authors' if i=='D39' else 'prior'),str(k),prior,after)
        self.checked['linear_distinct']=len(cells)
        for line in self.doc('D51','@').splitlines():
            if line.startswith('| GF(') and 'k' in line:
                q,n,d,k=map(int,re.findall(r'\d+',line)[:4])
                need(cells[q,n,d]==(k,'N1'),line)
                self.counts['D51']['carry']+=1
        need(self.counts['D51']['carry']==10,'D51 join')
        src='certificates/claims.csv'
        for ln,r in enumerate(self.rows('D48',src),2):
            lo,hi,a,b=map(int,(r['lo'],r['hi'],r['new_lo'],r['new_hi']))
            need(lo<=a<=b<=hi,(ln,r))
            c=self.counts['D48']
            c['up']+=int(b<hi)
            c['low']+=int(lo<a)
            c['closed']+=int(a==b)
            if r['upper_tag']=='N1':
                c['N1closed']+=int(a==b)
                self.win('D48',src,ln,'N1','distance ceiling',r['n']+','+r['k'],hi,b)
        for kind in ('subspace','covering'):
            src='results/'+kind+'_all_table.csv'
            for ln,r in enumerate(self.rows('D69',src),2):
                if r['grade']!='N1':continue
                metric=r.get('kind','covering')
                self.counts['D69'][metric]+=1
                self.win('D69',src,ln,'N1',metric,','.join(list(r.values())[:4 if kind=='subspace' else 3]),int(r['prior_with_Wave1']),int(r.get('U',r.get('L'))),'min' if kind=='subspace' else 'max')
        if self.info.get('U16')=='complete':
            text=self.doc('U16','@')
            receipt=(HERE/'U16_replay.txt').read_text()
            need(receipt.startswith(digest(text.encode())) and 'exit=0' in receipt.split('Lean 4.37.1')[1],'U16 pins')
            self.checked['U16_embedded_thm']=declarations(re.search(r'\x60{3}lean\n(.*?)\x60{3}',text,re.S)[1])[0]['theorem']
            for ln,line in enumerate(text.splitlines(),1):
                if '_3' not in line or 'BKLC.php' not in line or '−1' not in line:continue
                n,k=map(int,re.findall(r'\d+',line)[:2])
                old=min(map(int,re.findall(r'–(\d+)\]',line)))
                new=int(re.search(r'\*\*(\d+)\*\*',line)[1])
                need(f'{n} {k} {new+1} ' in receipt and (3,n,new+1) not in cells,'U16 collision')
                self.win('U16','@',ln,'N1','d vs Grassl and MinT',str((n,k)),old,new)
            need(self.counts['U16']['strict_N1']==7,'U16 rows')
        sphere=set()
        for i in ('D33','D42','D55'):
            src='comparisons.csv'
            for ln,r in enumerate(self.rows(i,src),2):
                d,n=int(r['d']),int(r.get('n',r.get('N')))
                if d>32:continue
                if i=='D55':
                    old,new=int(r['old_ticks']),int(r['new_ticks'])
                else:
                    old,new=[Fraction(r[a])*10**12 for a in (('cohn_t','ceil_12') if i=='D33' else ('cohn','new_ceiling'))]
                    need(old.denominator==new.denominator==1,(i,ln))
                if old<=new:continue
                need((d,n) not in sphere,(i,d,n))
                sphere.add((d,n))
                self.win(i,src,ln,'N1','ceiling ticks',str((d,n)),int(old),int(new))
                if r.get('export','True')=='True':self.counts[i]['export']+=1
        self.checked['spherical_distinct']=len(sphere)
        src='results/comparisons.csv'
        seen=set()
        for ln,r in enumerate(self.rows('D35',src),2):
            if r['status']=='improvement' and r['file'] not in seen:
                seen.add(r['file'])
                self.win('D35',src,ln,'N2-candidate','closed '+r['domain'],r['file'],int(r[r['domain']+'_closed']),int(r['rank']))
        for i,src in [('D46','results/scorecard.csv'),('D72','results/improvements.csv')]:
            seen=set()
            for ln,r in enumerate(self.rows(i,src),2):
                if i=='D46':
                    need(r['label']=='N1',r)
                    old,new=int(r['hurdle']),int(r['rank'])
                    seen.add(r['file'])
                    metric='rank '+r['field']
                else:
                    old,new=int(r['prior']),int(r['achieved'])
                    metric=r['metric']+' '+r['field']
                    seen.add(r['scheme'])
                self.win(i,src,ln,'N1',metric,r['format'],old,new)
            self.counts[i]['witnesses']=len(seen)
        src='scorecard.tsv'
        for ln,r in enumerate(self.rows('D47',src),2):
            if r['tag']=='N1 T':
                self.win('D47',src,ln,'N1','T',r['name'],int(r['count_threshold']),int(r['T']))
            elif r['tag']=='N1 D':
                need(int(r['T'])==int(r['count_threshold']),r)
                pairs=[int(r[d]) for u,d in [('paired_T','paired_D'),('previous_T','previous_D')] if r[u]==r['T'] and r[d].isdigit()]
                if pairs:self.win('D47',src,ln,'N1','depth at fixed T',r['name'],min(pairs),int(r['depth']))
                self.counts['D47']['depth_tag']+=1
        for i in ['D32','D53','D57','D60','D63','D70']:
            for ln,s in enumerate(self.doc(i,'@').splitlines(),1):
                if not s.startswith('|'):continue
                v=[x.strip().replace('**','').replace(',','') for x in s.strip('|').split('|')]
                num=lambda a:int(re.search(r'\d+',a)[0])
                def add(metric,k,o,n,way='min',tag='N1'):
                    self.win(i,'@',ln,tag,metric,k,o,n,way)
                if i=='D32' and v[-1]=='N2':add('T',v[0].split(']')[0][1:],num(v[3]),num(v[4]),tag='N2')
                if i=='D53' and v[0]=='N1' and v[1]!='Direct permutation upper bounds':
                    add('size',v[1],num(v[3]),num(v[4]),'max' if 'lower' in v[1] else 'min')
                if i=='D53' and len(v)==4 and v[0].isdigit() and '| Located upper |' in '\n'.join(self.doc(i,'@').splitlines()[:ln]):
                    add('permutation upper',','.join(v[:2]),num(v[2]),num(v[3]))
                if i=='D57' and 'candidates/' in s and len(v)==11:
                    n,k,d=map(int,re.findall(r'\d+',s)[:3])
                    need(k-int(v[5])==int(v[6]),s)
                    self.counts[i]['pooled_positive']+=int(int(v[7])>0)
                    add('CSS k',str((n,k,d)),int(v[5]),k,'max')
                if i=='D60' and 'N1' in v[-1] and v[3].isdigit():add('endpoint',v[0],num(v[1]),num(v[2]),'max' if 'K_' in v[0] else 'min')
                if i=='D63' and v[0]=='N1':add('S2 nodes',v[1],min(int(x) for x in v[2:4] if x.isdigit()),int(v[4]))
                if i=='D70' and 'results/s2_' in s:add('S2 nodes',num(v[0]),min(int(x) for x in v[1:4] if x.isdigit()),int(v[4]))
                if i=='D70' and len(v)==6 and 'S^' in v[0] and v[1].isdigit():add(v[0]+' nodes',v[1],int(v[2]),int(v[3]))
        for i in ('D67','D74'):
            if self.info.get(i)!='complete':continue
            src='results/'+('summary.csv' if i=='D67' else 'comparisons.csv')
            seen=set()
            for ln,r in enumerate(self.rows(i,src),2):
                if r.get('tag',r.get('label'))!='N1':continue
                if i=='D67':name,old,new,metric=r['id'],r['prior_order'],r['n'],r['class']
                else:name,old,new,metric=r['witness'],r['baseline'],r['order'],r['table']
                self.win(i,src,ln,'N1',metric,name,int(old),int(new),'min' if metric=='Cages' else 'max')
                seen.add(name)
            self.counts[i]['witnesses']=len(seen)
        for i in ('D66','D75'):
            if self.info.get(i)!='complete':continue
            for ln,r in enumerate(self.rows(i,'results/summary.csv'),2):
                if r['verdict']=='N1':
                    path=self.path(i,('results/' if i=='D66' else '')+r['path'])
                    need(hashed(path)==r['sha256'],r)
                    self.counts[i]['gap_witnesses']+=1
        # Decimal comparisons keep the source precision. Use one global W incumbent.
        lines=self.doc('D73','@').splitlines()
        for ln,metric,base,attained in (
                (34,'W at 20','34.49321564','34.492475632'),
                (34,'W at 40','34.488992000856','34.488450369'),
                (35,'W unrestricted','34.488156850','34.488145977'),
                (37,'VK fixed kernel asymptotic','48.1588','48.158307611'),
                (51,'joint coefficient 1','12.21124','12.211082857'),
                (51,'joint coefficient 2','9.54177','9.541694995')):
            need('N1' in lines[ln-1] and base in lines[ln-1] and
                 (attained in lines[ln-1] or attained in '\n'.join(lines[14:23])),metric)
            self.win('D73','@',ln,'N1',metric,'matched objective',Fraction(base),Fraction(attained))
        line=self.doc('D68','@').splitlines()[6]
        need(all(v in line for v in ['N1','0.084','41/12500','1/5500']),line)
        self.win('D68','@',7,'N1','KS normalized radius','nu=3/4',Fraction('0.084'),Fraction(41,12500))
        self.win('D68','@',7,'N1','SH containment ratio bound','printed box',1,Fraction(1,5500))
        need(len(self.claims)==len(set(tuple(x[:4]) for x in self.claims)),'duplicate metric key')
    def mutation_checks(self):
        # Extract one named receipt per suite. The row is a bounded subtotal, not a guess.
        def take(i,src,rx,description='receipt',expected=None):
            text=self.doc(i,src)
            m=re.search(rx,text,re.M)
            need(m is not None,(i,src,rx))
            vals=[int(v.replace(',','')) for v in m.groups()] if expected is None else expected
            number=sum(vals)
            self.mutations.append([i,str(self.path(i,src).relative_to(ROOT)),text.count('\n',0,m.start())+1,description,'+'.join(map(str,vals)),number,m[0][:180]])
            self.counts[i]['rejections']+=number
        for i,src,rx in [
            ('U7','LOCAL_R4_VERIFY_RECEIPT.md',r'(\d+)/6 detected'),
            ('D28','verification/exact.json',r'"corruption_rejections": (\d+)'),
            ('D33','receipts/R4.txt',r'corruptions=(\d+)'),
            ('D35','@',r'corruptions_rejected_by_both=(\d+)'),
            ('D40','KERNELS_DOOR40_PR_RECEIPT.md',r'(\d+)/7 corruptions rejected'),
            ('D42','receipts/R4.txt',r'Rejected mutations (\d+)'),
            ('D43','receipts/verify_door43_laver.IB.txt',r'cell_mutations=(\d+) mask_mutations=(\d+)'),
            ('D44','verification/r4.txt',r'Rejected (\d+) sign'),
            ('D45','KERNELS_DOOR45_PR_RECEIPT.md',r'mutation_count: (\d+)'),
            ('D46','results/r4.txt',r'(\d+)/24 rejected'),
            ('D47','receipts/R4.txt',r'REJECTED (\d+)/20 mutations'),
            ('D48','verification/default.txt',r'Adversarial mutations rejected (\d+) of 23'),
            ('D49','verification/r4.txt',r'Rejected (\d+) negative'),
            ('D69','@',r'rejects ([\d,]+) mutations')]:take(i,src,rx)
        for i,src,rx in [
            ('U16','@',r'ordinary LP witnesses, (\d+) rejections$'),
            ('C13','@',r'\*\*(\d+)/179 rejected\*\*'),
            ('C17','@',r'\*\*(\d+)/60 mutations were rejected\*\*'),
            ('M01','R4.txt',r'rejections: proof, comparison and parsing (\d+) wire (\d+)'),
            ('M02','R4.txt',r'cost rows, rejected (\d+)'),
            ('M03','R4.txt',r'(\d+) harness mutations rejected'),
            ('M03','R4.txt',r'PASS \| rejected mutations = (\d+)'),
            ('M04','R4.txt',r'(\d+) rejections per run'),
            ('M05','R4.txt',r'"pinned_mutations":(\d+)'),
            ('M06','R4.txt',r'Rejected archive bit edits and separate controls \((\d+), (\d+)\)'),
            ('M07','R4.txt',r'^rejected (\d+) \{'),
            ('M08','R4.txt',r'"mutation_count": (\d+)'),
            ('M09','R4.txt',r'mutations rejected (\d+)')]:
            if self.info.get(i)=='complete':take(i,src,rx)
        take('D51','@','Eleven negative controls were rejected','seven arithmetic and four source',[7,4])
        modes=[self.doc('D41','receipts/'+label+'.log').splitlines()[1:]
               for label in ('isolated','optimized','warnings')]
        need(modes[0]==modes[1]==modes[2] and modes[0][-1].startswith('PASS 12 codes'),'D41 modes')
        runs=[json.loads(s,parse_float=str,parse_constant=bad) for s in modes[0][:-1]]
        need(len(runs)==len({r['slug'] for r in runs})==12 and
             all(set(r['rejected'])=={'flip_X_bit','inflate_circuit','inflate_d','nonplanar_addition',
                 'remove_flag_coupling','swap_slots'} and all(r['rejected'].values()) for r in runs),'D41 rejection keys')
        take('D41','receipts/isolated.log','"rejected":','one six-fault dictionary per slug',
             [len(r['rejected']) for r in runs])
        slots=re.search(r'All (\d+) unmerged ordinary .*?All (\d+) nonzero cubic slots',self.doc('D38','@'))
        self.checked['D38_perturbations_outside_rejections']=sum(map(int,slots.groups()))
        take('D39','verification/base.log','seven semantic mutation tests','seven',[7])
        take('D32','@',r'12/12.*six multiplier corruptions and a changed algebraic target','main, multiplier, algebra',[12,6,1])
        fail=json.loads(self.doc('D30','verification/r4_standard.json'),parse_float=str)['exact']['rejected']
        need(all(v is True for v in fail.values()),'D30')
        take('D30','verification/r4_standard.json','"rejected":','exact flags',[len(fail)])
        columns=[line.split('|')[2:-1] for line in self.doc('D31','@').splitlines() if re.match(r'^\| [\d-]+[b]? \| rejected \|',line)]
        need(len(columns)==6,'D31 rows')
        take('D31','@','### Corruptions rejected','non-dash cells, including two fixed crossings',[sum(v.strip()!='—' for v in row) for row in columns])
        for n,rx in {
            34:r'(\d+)/24 corruptions rejected',50:r'negative_controls (\d+)',53:r'PASS mutations rejected (\d+)',
            55:r'REJECTED (\d+) mutations',56:r'(\d+) adversarial rejections',57:r'(\d+) mutants rejected',
            58:r'PASS (\d+)/32 adversarial mutations',59:r'(\d+) semantic mutations rejected',60:r'Mutations rejected (\d+)/33',
            61:r'Rejected (\d+)/34 planted faults',62:r'MUTATIONS \| (\d+) rejected',63:r'(\d+) rejections per mode',
            65:r'(?s)(\d+) negative tests.*?(\d+) mutations rejected.*?(\d+) mutations rejected',
            66:r'witnesses 200 mutations (\d+)',67:r'negative mutations rejected (\d+)',
            71:r'(\d+)/144 distinct mutations rejected',72:r'total_rejected (\d+)',73:r'Semantic mutations rejected (\d+) of 225',
            74:r'Total distinct mutation checks rejected (\d+)/244',75:r'^Rejected (\d+) \{',80:r'^REJECTED (\d+) \{'
        }.items():
            if self.info.get('D'+str(n))=='complete':take('D'+str(n),'R4.txt',rx)
        for rx in [r'KS/SH/Lorenz negative tests rejected (\d+)',r'Matched SH rejected (\d+)',r'NS rejected (\d+)',r'energy mutations rejected: (\d+)',r'gap mutations rejected: (\d+)']:take('D68','R4.txt',rx)
        for rx in ('S2','Higher-sphere','SIC'):take('D70','R4.txt',rx+r' mutations rejected=(\d+)')
        lines=self.doc('D64','R4.txt').splitlines()
        for line in lines:
            m=re.search(r'(?:rejected(?: mutations)?|mutations)[ =](\d+)(?: mutations)?$',line)
            if m:take('D64','R4.txt','^'+re.escape(line[:m.start()])+r'.*?(\d+)(?: mutations)?$', 'per subtest')
        for n in (72,75):
            if self.info.get('D'+str(n))!='complete':continue
            txt=self.doc('D'+str(n),'R4.txt')
            items=parse(re.search(r'^[Rr]ejected (?:\d+ )?(\{.*\})$',txt,re.M)[1])
            need(sum(items.values())==self.counts['D'+str(n)]['rejections'],n)
    def spot(self):
        # D29 staged evidence, with a separately hash-matched local source set.
        k=self.checked
        k['U16_replay']=hashed(HERE/'U16_replay.txt')
        if self.info.get('D80')=='complete':
            cases=set()
            for row in self.rows('D80','brackets.tsv'):
                lo,hi,w,ref,diff,ratio,lower,trial=map(Fraction,list(row.values())[1:])
                need(lo<=lower<=trial<=hi and w==hi-lo and diff==ref-lo and ratio==lo/ref,row['case'])
                cases.add(row['case'])
            need(len(cases)==19,'energy cases')
            r4=self.doc('D80','R4.txt')
            suite=parse(re.search(r'^REJECTED \d+ (\{.*\})$',r4,re.M)[1])
            need(sum(suite.values())==self.counts['D80']['rejections'],'D80 accounting')
            payloads={digest(self.read(self.path('D80','verification'+str(i)+'.txt'))) for i in range(3)}
            need(len(payloads)==1 and r4.count(next(iter(payloads)))==3,'D80 output mismatch')
            k['D80_energy_brackets']=len(cases)
        if self.info.get('C13')=='complete':
            c13=(HERE/'C13_replay.txt').read_text()
            need(c13.startswith(digest(self.doc('C13','@').encode())) and
                 c13.count('does not depend on any axioms')==6 and c13.count('exit=0')==4 and
                 'rejected 179 of 179' in c13 and self.counts['C13']['embedded_theorem']==6,'C13')
            k['C13_replay']=hashed(HERE/'C13_replay.txt')
        if self.info.get('C17')=='complete':
            c17=(HERE/'C17_replay.txt').read_text()
            need(c17.startswith(digest(self.doc('C17','@').encode())) and
                 self.counts['C17']['embedded_theorem']==8 and 'exit=0' in c17,'C17')
            k['C17_replay']=hashed(HERE/'C17_replay.txt')
        if self.info.get('M08')=='complete':
            revision=parse(self.doc('M08','checks.json'))
            lines=(HERE/'M08_replay.txt').read_text().splitlines()
            need(lines[0].endswith(digest(self.read(self.path('M08','compatibility.py')))),'edits')
            cap=set()
            for line in lines[1:]:
                title,raw,fixed,status=line.split()
                if title=='CoreCertKernel':
                    need(raw==fixed==revision['core']['compile']['source'],title)
                else:
                    m=revision['modules'][title]
                    need(raw==m['original']['sha256'] and fixed==m['revised']['sha256'],title)
                need(status=='exit=0' and any(r[0].endswith('/'+title+'.lean') and r[2]==raw for r in self.lean),title)
                cap.add(title)
            need(len(cap)==8 and 'CoreCertKernel' in cap,'replay count')
            k['M08_replay']=hashed(HERE/'M08_replay.txt')
        if self.info.get('M01')==self.info.get('M06')=='complete':
            m=re.search(r'all-degree envelope (\S+) (\S+) width (\S+)',self.doc('M01','R4.txt'))
            lo,hi,w=map(Fraction,m.groups())
            need(hi-lo==w and lo>Fraction('34.48812') and
                 '[34.48812211044,34.488145977)' in self.doc('M06','R4.txt') and
                 (lo,hi)==(Fraction('34.48812211044'),Fraction('34.488145977')),'refinement')
            k['refined_landau_width']=str(w)
        for f in ('receipts/build.exit','receipts/axioms.exit','receipts/final/lake-build.exit','receipts/final/axioms.exit'):
            need(self.doc('D29',f).strip()=='0',f)
        ax=self.doc('D29','receipts/axioms.log')
        names=re.findall(r"^'(.+)' (?:does not depend on any axioms|depends on axioms:)",ax,re.M)
        need(len(names)==len(set(names))==self.counts['D29']['thm']==651,'axiom mismatch')
        need(not set(re.findall(r'[\w.]+', ' '.join(re.findall(r'\[(.*?)\]',ax))))-{'propext','Classical.choice','Quot.sound'},'extra axioms')
        replay=self.doc('D29','receipts/final/leanchecker.tsv').splitlines()
        need(len(replay)==8 and all(x.endswith('\t0') for x in replay),'D29 replay')
        k['D29']={'names':len(names),'axiom_free':ax.count('does not depend on any axioms'),'staged_exit_zero':len(replay)}
        # GF(4) bit planes encode a + b X with X^2 = 1+X. Recover weights via dual.
        h=int(re.search(r'def h119 : Nat := (0x[0-9a-f]+)',self.doc('D51','NewOptimalCodesCert.lean'))[1],16)
        cols=[h>>(18*j)&(4**9-1) for j in range(119)]
        need(cols[:9]==[4**j for j in range(9)] and h>>2142==0,'D51 parity matrix')
        B=Counter()
        def extend(j,lo,hi):
            if j==9:
                B[(lo|hi).bit_count()]+=1
                return
            a,b=planes[j]
            for x,y in ((0,0),(a,b),(b,a^b),(a^b,a)):
                extend(j+1,lo^x,hi^y)
        planes=[tuple(sum(((v>>(2*j+i))&1)<<l for l,v in enumerate(cols)) for i in (0,1)) for j in range(9)]
        extend(0,0,0)
        A=[]
        for d in range(6):
            z=sum(n*sum((-1)**j*3**(d-j)*comb(w,j)*comb(119-w,d-j) for j in range(d+1)) for w,n in B.items())
            need(z%4**9==0,'nonintegral weight')
            A.append(z//4**9)
        need(A==[1,0,0,0,0,173100] and B.total()==4**9,'D51 MacWilliams')
        k['D51']={'weights_0_through_5':A,'dual_words':B.total(),'report_table':int(re.search(r'\| GF\(4\) \| 119 .*\| 5 \| ([0-9,]+) \|',self.doc('D51','@'))[1].replace(',',''))}
        # D53. Reconstruct all maps from the text and compare the complete histogram.
        t=self.doc('D53','@')
        f=tuple(map(int,re.search(r'f = \(([0-9,]+)\)',t)[1].split(',')))
        slopes=list(map(int,re.findall(r'\d+',re.search(r'intercepts and slopes ([0-9, ]+)',t)[1])))
        P=[tuple((f[(x+j)%19]+b)%19 for x in range(19)) for j in range(19) for b in range(19)]
        P.extend(tuple((a*x+b)%19 for x in range(19)) for a in slopes for b in range(19))
        need(len(set(P))==494 and all(len(set(p))==19 for p in P),'D53 maps')
        hist=Counter(sum(x!=y for x,y in zip(u,v)) for u,v in combinations(P,2))
        need(hist=={17:30324,18:56677,19:34770},'D53 distances')
        k['D53']={str(a):b for a,b in hist.items()}
        # D55, exact dot products with the positive denominator first.
        s=parse(self.doc('D55','codes/d11-n0316.json'))
        vs=s['vectors']
        need(len(vs)==316 and all(len(v)==12 and v[0]>0 and v[0]**2==sum(x*x for x in v[1:]) for v in vs),'D55 norms')
        top=max(Fraction(sum(x*y for x,y in zip(a[1:],b[1:])),a[0]*b[0]) for a,b in combinations(vs,2))
        ticks=-((-top.numerator*10**12)//top.denominator)
        need(top==Fraction(s['maximum']) and ticks==458504915837 and ticks<s['baseline'][2],'D55 cap')
        k['D55']={'pairs':comb(len(vs),2),'ceiling_ticks':ticks,'old':s['baseline'][2]}
        # D66, encode positive and negative supports separately.
        for w in (95,127,143,159):
            m=parse(self.doc('D66','results/weighing_butson/W184_%d.json'%w))['matrix']
            need(len(m)==184 and all(len(r)==184 and set(r)<=set('+-0') for r in m),'D66 matrix')
            pairs=[tuple(sum(1<<j for j,x in enumerate(row) if x==c) for c in '+-') for row in m]
            need(all((a|b).bit_count()==w for a,b in pairs),'D66 weight')
            need(all(((a&c)|(b&d)).bit_count()==((a&d)|(b&c)).bit_count() for (a,b),(c,d) in combinations(pairs,2)),'D66 Gram')
        k['D66']=[95,127,143,159]
        # D72. Rebuild the tensor of a concrete example and both controls.
        for prefix in ('prior_sparse','sparse','cse'):
            obj=parse(self.doc('D72','results/schemes/'+prefix+'_3x3x5.json'))
            t=Counter()
            nnz=0
            for u,v,w in obj['terms']:
                need((len(u),len(v),len(w))==(9,15,15) and set(u+v+w)<={-1,0,1},prefix)
                nnz+=sum(x!=0 for x in u+v+w)
                for i,x in enumerate(u):
                    for j,y in enumerate(v):
                        if x*y:
                            for l,z in enumerate(w):
                                if z:t[i,j,l]+=x*y*z
            target=Counter({(3*i+j,5*j+l,5*i+l):1 for i in range(3) for j in range(3) for l in range(5)})
            need(t==target and nnz==obj['nnz'] and len(obj['terms'])==36,prefix)
            k['D72_'+prefix]={'support':nnz,'reported_additions':sum(obj['adds'])}
        # D73 integer autocorrelations prove nonnegativity and the upper endpoint.
        for degree,w in parse(self.doc('D73','results/landau.json')).items():
            c=[(2 if j else 1)*sum(u*sum(a*b for a,b in zip(v,v[j:])) for u,v in w['sos']) for j in range(int(degree)+1)]
            need(all(u>0 and len(v)==len(c) for u,v in w['sos']) and c==w['coeff'] and min(c)>=0 and c[1]>c[0]>0,degree)
            def below(z):
                x=z*(c[0]+c[1])-sum(c[1:])*10**9
                return x>0 and x*x>4*z*z*c[0]*c[1]
            bound=w['floors']['landau']
            need(not below(bound) and below(bound+1),degree)
            k['D73_cap_'+degree]=bound+1
        if self.info.get('D74')=='complete':
            graph=parse(self.doc('D74','results/interconnects/d_3_6.json'))
            adj=graph['adj']
            need(len(adj)==432 and all(len(set(row))==len(row)==3 for row in adj),'degree')
            diam=0
            for start in range(len(adj)):
                dist={start:0}
                q=deque([start])
                while q:
                    a=q.popleft()
                    for b in adj[a]:
                        if b not in dist:
                            dist[b]=dist[a]+1
                            q.append(b)
                need(len(dist)==432,'graph coverage')
                diam=max(diam,max(dist.values()))
            need(diam==6,'D74 diameter')
            perms=[tuple(p) for p in graph['S']]
            words={0:tuple(range(9))}
            need(all(sorted(p)==list(range(9)) for p in perms) and len(perms)==3,'permutations')
            def perm_product(a,b):return tuple(a[x] for x in b)
            for orient in (0,1):
                words={0:tuple(range(9))}
                q=deque([0])
                while q:
                    a=q.popleft()
                    for b,s in zip(adj[a],perms):
                        if b not in words:
                            words[b]=perm_product(words[a],s) if orient else perm_product(s,words[a])
                            q.append(b)
                if len(set(words.values()))==432 and all(words[b]==(perm_product(words[a],s) if orient else perm_product(s,words[a])) for a in words for b,s in zip(adj[a],perms)):break
            else:raise ValueError('D74 action')
            k['D74']={'order':len(words),'diameter':diam,'outdegree':3}
    def export(self):
        complete=sorted((i for i,state in self.info.items() if state=='complete'),key=order)
        reviews=list(csv.DictReader(io.StringIO((HERE/'tiers.tsv').read_text()),delimiter='\t'))
        need(sorted([r['id'] for r in reviews],key=order)==complete,('review IDs',set(complete)^set(r['id'] for r in reviews)))
        for r in reviews:
            need(r['pillar'] in list('QCAFPIV') and r['tier'] in ('1','2','3') and r['review']
                 and 1<=int(r['anchor'])<=len(self.doc(r['id'],'@').splitlines()),r)
        self.checked['tiers']=dict(Counter(r['tier'] for r in reviews))
        self.checked['tiers_sha256']=hashed(HERE/'tiers.tsv')
        checks={}
        for p in sorted((HERE/'lean_checks').glob('*.txt')):
            if p.name=='toolchain.txt':continue
            lines=p.read_text().splitlines()
            h,name=lines[0].split('  ../')
            need(self.sources[name][2]==h,('Lean source drift',name))
            checks[name]=int(lines[2].split('=')[1])
        self.checked['lean_exits']=checks
        for name,rc in checks.items():
            self.counts[key(name.split('/')[0])]['lean_clean' if rc==0 else 'lean_failed']+=1
        # All counts concern source instances, except where explicitly deduplicated.
        fields='N0 N1 N2 OBSTRUCTION strict_N1 strict_N2 strict_N2-candidate gap_witnesses rejections files thm heads lean_clean lean_failed embedded_theorem obstruction_blocks'
        rows=[]
        for i in sorted(self.info,key=order):
            src=self.report.get(i,'')
            rows.append([i,self.info[i],src,self.sources[src][2] if src else '']+[self.counts[i][k] for k in fields.split()])
        def aggregate(ids):
            total=Counter()
            for i in ids:total.update(self.counts[i])
            return {s:total[s] for s in fields.split()}
        tables={
            'recent_inputs.json':enc(self.recent),
            'studies.tsv':tsv('id state primary_file sha256 '+fields,rows),
            'sources.tsv':tsv('path kind bytes sha256',([n,*r] for n,r in sorted(self.sources.items()))),
            'manifests.tsv':tsv('manifest line target declared actual status',self.manifest),
            'evidence.tsv':tsv('id path line kind line_sha256 excerpt',self.evidence),
            'quoted_sha256.tsv':tsv('path line literal',self.references),
            'lean.tsv':tsv('path scope sha256 heads theorem lemma flags comment_depth categories',self.lean),
            'embedded.tsv':tsv('id path line language sha256 heads theorem lemma flags comment_depth',self.embedded),
            'obstructions.tsv':tsv('id path line tokens role excerpt',self.obstructions),
            'comparisons.tsv':tsv('id grade metric key comparator achieved direction path line',sorted(self.claims)),
            'mutations.tsv':tsv('id path line scope components per_run excerpt',sorted(self.mutations))
        }
        counts=Counter(self.kinds.values())
        self.checked['distinct_obstruction_lines']=len(self.obstructions)
        self.checked['measured_suites']=len({row[0] for row in self.mutations})
        self.checked['lean_all_heads']=sum(row[3] for row in self.lean)
        self.checked['lean_all_theorems']=sum(row[4] for row in self.lean)
        self.checked['lean_distinct_files']=len(set(row[2] for row in self.lean))
        self.checked['lean_unique_file_theorems']=sum({r[2]:r[4] for r in self.lean}.values())
        self.checked['lean_completed_clean_theorems']=sum(r[4] for r in self.lean if checks.get(r[0])==0 and key(r[0].split('/')[0]) in complete)
        self.checked['named_R4']=sum(Path(p).name.lower()=='r4.txt' for p in self.kinds)
        self.checked['manifest_only']=dict(Counter(r[-1] for r in self.manifest if r[0].endswith('SHA256SUMS')))
        self.checked['exact_R4']=sum(Path(p).name=='R4.txt' for p in self.kinds)
        self.checked['upper_tag_rows']=len(self.claims)
        snapshot={'states':self.info,'complete':complete,'complete_count':len(complete),'totals':aggregate(complete),
                  'indexed':counts,'all_studies':{i:self.counts[i] for i in self.info},'checks':self.checked,
                  'sources_by_kind':self.kinds,'tables':{n:digest(b) for n,b in tables.items()}}
        tables['inventory.json']=enc(snapshot)
        return tables,snapshot

def validate(expected,observed,where):
    if expected!=observed:
        if isinstance(expected,bytes) and isinstance(observed,bytes):
            a,b=expected.splitlines(),observed.splitlines()
            first=next((j for j,(x,y) in enumerate(zip(a,b),1) if x!=y),min(len(a),len(b))+1)
            raise ValueError(f'{where} changed at line {first}')
        raise ValueError('mismatch '+where)
def source_audit():
    for path in (HERE/'verify_portfolio_meta_audit.py', HERE/'run_r4.py',HERE/'check_lean.py',HERE/'check_extra.py',HERE/'assemble_roadmap.py'):
        if not path.exists():raise ValueError('absent '+path.name)
        for n in ast.walk(ast.parse(path.read_bytes())):
            need(not isinstance(n,ast.Assert),path.name+' bare assertion')
            need(not(isinstance(n,ast.Constant) and isinstance(n.value,(float,complex))),path.name+' inexact literal')
            need(not(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id in ('float','complex')),path.name+' inexact conversion')
            need(not(isinstance(n,ast.BinOp) and isinstance(n.op,ast.Div) and isinstance(n.left,ast.Constant) and isinstance(n.left.value,int)),'literal division')

def mutation_trials(tables, obj):
    # Same byte comparator used for all persisted tables. Never alter upstream files.
    inv=tables['inventory.json']
    trials=[]
    def reject(label,f):
        try:f()
        except (ValueError,FileNotFoundError):trials.append(label)
        else:raise ValueError('survived '+label)
    for label,field in [('N1','strict_N1'),('N2','strict_N2'),('Lean','thm'),('obstruction','OBSTRUCTION'),('negative_controls','rejections')]:
        copy=parse(inv)
        copy['totals'][field]+=1
        reject(label,lambda:validate(inv,enc(copy),'inventory.json'))
    copy=parse(inv)
    copy['tables']['studies.tsv']='0'*64
    reject('hash',lambda:validate(inv,enc(copy),'inventory.json'))
    reject('float_literal',lambda:parse('{"count":1.5}'))
    with tempfile.TemporaryDirectory(dir=HERE) as folder:
        sample=Path(folder)/'R4.txt'
        sample.write_bytes((HERE/'U16_replay.txt').read_bytes())
        pin=obj['checks']['U16_replay']
        validate(pin,hashed(sample),'positive receipt control')
        sample.write_bytes(sample.read_bytes()+b'!')
        reject('corrupted_file',lambda:validate(pin,hashed(sample),'receipt'))
        sample.unlink()
        reject('missing_file',lambda:hashed(sample))
    for n in ('sources.tsv','lean.tsv','mutations.tsv','comparisons.tsv','manifests.tsv','obstructions.tsv'):
        reject(n,lambda:validate(tables[n],tables[n].split(b'\n',1)[1],n))
    p=next(p for p in obj['sources_by_kind'] if p.endswith('R4.txt'))
    badhash='0'*64
    reject('receipt_sha256',lambda:validate(badhash,hashed(ROOT/p),p))
    return trials
def main():
    cli=argparse.ArgumentParser(description=__doc__)
    mode=cli.add_mutually_exclusive_group()
    mode.add_argument('--freeze',action='store_true',help='explicitly replace generated evidence after review')
    mode.add_argument('--pinned',action='store_true',help='verify only original path set, ignoring later arrivals')
    mode.add_argument('--live',action='store_true',help='default, require the discovery set to match')
    args=cli.parse_args()
    source_audit()
    kinds={} if args.pinned else discover()
    if not args.freeze:
        old=parse((HERE/'inventory.json').read_bytes())
        pins=old['sources_by_kind']
        if not args.pinned:
            changed=sorted(n for n,v in pins.items() if kinds.get(n)!=v)
            need(not changed,('missing or changed source',changed[:4]))
            added=sorted(set(kinds)-set(pins))
            need(not added,('arrivals',added[:6]))
        kinds=pins
    frozen=None
    if args.pinned:
        f=HERE/'recent_inputs.json'
        validate(old['tables'][f.name],hashed(f),f.name)
        frozen=parse(f.read_bytes())
    a=Audit(kinds,frozen)
    a.inspect()
    a.table_checks()
    a.mutation_checks()
    a.spot()
    tables,result=a.export()
    if args.freeze:
        for n,b in tables.items():(HERE/n).write_bytes(b)
    else:
        for n,b in tables.items():validate((HERE/n).read_bytes(),b,n)
    trials=mutation_trials(tables,result)
    for field in ('complete_count','complete','indexed','totals'):
        print(field,json.dumps(result[field],sort_keys=True))
    for k in sorted(result['checks']):
        if k!='lean_exits':print(k,json.dumps(result['checks'][k],sort_keys=True))
    print('inventory.json',digest(tables['inventory.json']))
    print('negative_cases_rejected',len(trials),' '.join(trials))
    print('PASS frozen census and bounded arithmetic checks. Upstream exceptions retained.')
if __name__=='__main__':
    try:main()
    except (OSError,ValueError,KeyError,IndexError) as e:
        print('REJECT',e,file=sys.stderr)
        sys.exit(1)
