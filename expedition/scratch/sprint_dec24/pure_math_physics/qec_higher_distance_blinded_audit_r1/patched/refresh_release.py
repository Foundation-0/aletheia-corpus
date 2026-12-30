"""One-time migration on a patched, writable copy of the audited snapshot.
No search, solver, or mathematical data changes. Regenerate the manifest last.
"""
import gzip
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parent
old = root / 'SHA256SUMS'
def digest(b):
    return hashlib.sha256(b).hexdigest()

if digest(old.read_bytes()) != '362fee72788e812b6d65a6957e2728a1445beb77eddbfdd198e4809b0a9ef41f':
    raise SystemExit('Expected original manifest. Apply the patch to a fresh copy.')
files = {p:h for h,p in (s.split('  ') for s in old.read_text().splitlines())}
changes = {}
for f,h in files.items():
    path = root / f
    data = path.read_bytes()
    if f in {'verify_qec_higher_distance.py','mutate_qec_higher_distance.py',
             'solver/build_certs.py','CANDIDATE_QEC_REPORT.md','PRIOR_ART_QEC_HIGHER_DISTANCE.md'}:
        continue
    if digest(data) != h:
        raise SystemExit('Unexpected original file: '+f)
    if not f.startswith('certificates/') or f.endswith('positive_controls.json'):
        continue
    compressed = f.endswith('.gz')
    c = json.loads(gzip.decompress(data) if compressed else data)
    if c['novelty']=='N1':
        c.update(novelty='N0', novelty_note='Rational G1 reproof. Exact algebraic certificates already in arXiv:2603.19901, Sec. 4.2.',
                 published_upper=str(c['K']-1)+' (Angles Munne and Huber, arXiv:2603.19901, Table 4.1)')
    elif c['id']=='A_q2_n11_K54_d3_lp':
        c.update(published_upper='42 (Angles Munne and Huber, arXiv:2603.19901, Table 4.1), LP 53',
                 novelty_note='Historical LP threshold only')
    elif c['id']=='C_q3_n6_K10_d3_lp':
        c['published_upper']=c['published_upper'].replace('Table 3','Table 2')
    elif c['id'] in ('C_q3_n7_K2_d4_lp','C_q3_n9_K16_d4_lp'):
        c['novelty_note']='Conservative N0. Huber-Grassl Table 2 covers QMDS families only.'
    elif c['id']=='A_q2_n9_K14_d3_lp':
        c['best_known_lower']='12: Yu-Chen-Lai-Oh ((9,12,3))'
    elif c['id']=='A_q2_n10_K25_d3_lp':
        c['best_known_lower']='24: Yu-Chen-Oh ((10,24,3))'
    else:
        continue
    del c['payload_sha256']
    def compact():
        return json.dumps(c,sort_keys=True,separators=(',',':')).encode()
    c['payload_sha256']=digest(compact())
    changes[path] = (gzip.compress(compact(),compresslevel=9,mtime=0) if compressed
                     else json.dumps(c,sort_keys=True,indent=1).encode())
for path,data in changes.items():
    path.write_bytes(data)
names = sorted(set(files) | {'refresh_release.py'})
old.write_text(''.join(digest((root/f).read_bytes())+'  '+f+'\n' for f in names))
print('Migrated metadata on',len(changes),'certificates. SHA256SUMS',digest(old.read_bytes()))
