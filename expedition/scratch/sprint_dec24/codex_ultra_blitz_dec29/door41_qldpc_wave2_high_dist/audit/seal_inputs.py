from pathlib import Path
import hashlib, json,csv, sys, re, zipfile
def data(path):return json.loads(Path(path).read_bytes())
def dig(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def need(x,m):
    if not x: raise ValueError(m)
sys.path.insert(0,str(Path('puncture').resolve()))
import replay
recipes=replay.records()
names=Path("selection.txt").read_text().split()
results={r['slug']:r for r in map(json.loads,Path('receipts/isolated.log').read_text().splitlines()[1:-1])}
need(len(names)==12 and set(names)==set(results),'slugs')
standard='verify circuit milp integrity authorship blobs tree orphans budget certs prose format verify_all'.split()
other='submit sat replay scope budget_ci duplicates frontier'.split()
files=[]
with open('receipts/status.csv','w') as f,open('receipts/reconstruction.log','w') as rep:
    writer=csv.writer(f)
    writer.writerow(['slug',*standard,*other,'code_tests','circuit_tests','verify_all_result','board_peak_kib'])
    for s in names:
        r=Path('receipts')/s
        code=data(f'codes/{s}.json')
        result=results[s]
        n,k,d=[int(v) for v in s.split('-')[:3]]
        if s in recipes:
            reconstructed=replay.replay(recipes[s])
        else:
            m=n//2
            B=[0,4,8,15] if n==44 else [0,1,4,11]
            reconstructed={'X':[sorted([j,(j+1)%m]+[m+(j+b)%m for b in B])for j in range(m-1)],
                'Z':[sorted([(j-b)%m for b in B]+[m+j,m+(j-1)%m])for j in (range(m-1) if n==44 else range(1,m))]}
        need(reconstructed==code['checks'],s+' reconstruction')
        route=data(f'routing/{s}.json')
        labels={(j,q):str(i) for i,row in enumerate(route['edges']) for j,q in row}
        rows=code['checks']['X']+code['checks']['Z']
        words=[''.join(labels[j,q] for q in row) for j,row in enumerate(rows)]
        note=Path('notes',s+'.md').read_text()
        need(words==note.split(chr(96)*3)[-2].split(),s+' note route')
        print(s,'rows and routing verified',file=rep)
        rc=[int((r/(a+'.rc')).read_text()) for a in standard+other]
        need(not any(rc),s+str(rc))
        sub=data(r/'submit.json')
        need(sub['ok'] and sub['novelty']['board_advancing'] and sub['dedup']['checked'],s+' gate')
        v,c=[data(r/(t+'.log')) for t in ['verify','circuit']]
        for x in (v,c):need(x['ok'] and all(y['ok'] for y in x['checks']),s+' internal checks')
        sat=data('certs/'+s+'.json')
        milp=data(r/'milp.log')
        for x in (sat,milp):
            need(x['d_exact'] and all(x['sides'][u]['exact'] and x['sides'][u]['value']==d for u in 'XZ'),s+' exact')
        need(all(code['distance'][u]['witness_provenance']['survived_samples']==2000000 for u in 'XZ'),s+' accelerated samples')
        for u in 'XZ':
            m=result[u]['memory']
            need(m['d_circ']==d==result[u]['distance'] and c['computed'][u]['mechanisms']==m['mechanisms'],s+' memory '+u)
        need(len(result['rejected'])==6,s+' negative tests')
        need('2 of 2 sides verified' in (r/'replay.log').read_text(),s+' proof replay')
        board=(r/'verify_all.log').read_text().strip().splitlines()[-1]
        need(board=='12113/12113 passed',s+board)
        writer.writerow([s,*rc,len(v['checks']),len(c['checks']),board,(r/'verify_all.rss_kb').read_text().strip()])
        public=[*(r/'paths.txt').read_text().splitlines(),f'drafts/{s}.title.txt',f'drafts/{s}.md',f'patches/{s}.patch']
        need(len(public)==8,s+' file count')
        for name in public:
            buf=Path(name).read_text()
            need(not re.search('—|/home/|door[0-9]|/tmp/|wave [12]|sprint_dec|internal id',buf,re.I),name)
            if name in public[:5]:need(dig(name)==dig(Path('.runs')/s/name),name)
        files+=public
logs=[]
for name in ('isolated','optimized','warnings'):
    need(int(Path('receipts',name+'.rc').read_text())==0,name)
    log=Path('receipts',name+'.log').read_text().splitlines()
    need(log[-1]=='PASS 12 codes and 24 memory experiments',name)
    logs.append(log[1:])
need(logs[0]==logs[1]==logs[2] and dig('verify_door41_qldpc.py') in Path('receipts/independent-source.txt').read_text(),'R4')
need(int(Path('receipts/drat.rc').read_text())==0 and len(Path('receipts/drat.csv').read_text().splitlines())==131,'DRAT')
need(len(set(files))==96,'file set')
manifest=Path('SUBMISSION_SHA256SUMS')
manifest.write_text(''.join(f'{dig(f)}  {f}\n' for f in sorted(files)))
with zipfile.ZipFile('submission_pack.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as out:
    for name in [str(manifest),*sorted(files)]:out.write(name)
with zipfile.ZipFile('submission_pack.zip') as arc:
    need(arc.testzip() is None and all(arc.read(p)==Path(p).read_bytes() for p in arc.namelist()),'archive check')
print('12 reconstructions, 12 routing maps, 156 main checks, 84 additional checks, R4, 130 proof replays, 96 files passed')
