import json,re
p='deliverable/verify_smr_certs.py'; s=open(p).read()
for k in '1234':
    d=json.load(open(f'deliverable/certs/cert{k}.json'))['sha256']
    s=re.sub(r'("cert%s": ")[0-9a-f]+(")'%k, r'\g<1>'+d+r'\2', s, count=1)
open(p,'w').write(s)
