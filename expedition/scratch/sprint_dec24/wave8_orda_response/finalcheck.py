from results import *
before=json.loads((root/'first.jsonlog').read_bytes().rsplit(b'\n',2)[0])['results']
previous=before['suite3_matched_ood_extrapolation'].pop('paired_study')
diagnostic=study.pop('perturbed_512')
if previous!=study or before!=data: raise SystemExit('data changed')
print('CHECKPOINT RESULTS IDENTICAL')
print(diagnostic)
extra=sum(s['clusters'] for s in diagnostic['screens'].values())
print('Additional', extra, 'all',extra+study['clusters_checked'])
if sum(s['violations'] for s in diagnostic['screens'].values())!=0: raise ValueError('perturbation violations')
if round(diagnostic['screens']['legacy_id']['cluster_skip']*100,2)!=49.54 or round(diagnostic['screens']['pca']['entry_skip']*100,2)!=60.49:
    raise ValueError('perturbation changed')
for key in ('fp16_at_16','fp16_at_436'):
    if sum(m[key]['fixed_failures'] for m in c): raise ValueError(key)
if sum(m["q15_16"]["rows"] for m in c)!=5508: raise ValueError('rows')
for n in ('256','512'):
    for m in c[1:]:
        r=m['routing'][n]
        counts=r['screens']
        for k,s in counts.items():
            if s['entries']!=48*4*(int(n)-1) or s['entry_skip']!=s['skipped_entries']/s['entries'] or s['cluster_skip']!=s['skipped_clusters']/s['clusters'] or s['violations']!=0: raise ValueError((n,k))
        if counts['pca']['skipped_entries'] <= counts['legacy_id']['skipped_entries']: raise ValueError('PCA')
if any((root/(s+'.err')).stat().st_size for s in ('standard','optimized','warnings')): raise ValueError('unexpected stderr')
p=Path('README.md')
import re
digest=hashlib.sha256((root/'standard.out').read_bytes()).hexdigest()
text=re.sub(r'(?<=SHA-256 of stdout was `)[0-9a-f]{64}',digest,p.read_text())
if digest not in text:raise ValueError('digest')
p.write_text(text)
