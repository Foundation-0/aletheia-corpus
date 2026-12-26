import os,hashlib,json
from pathlib import Path
p=Path(os.environ['C'])/'cortex-artificial-cognition'/'data'
for f in sorted(p.glob("v[45]*.json")):
 if not 44<=int(f.name[1:3])<=52:continue
 j=json.loads(f.read_text())
 if not isinstance(j,dict) or not {'sha256','canonical_sha256'}.intersection(j):continue
 h=j.pop('sha256' if 'sha256' in j else 'canonical_sha256')
 b=json.dumps(j,sort_keys=True,separators=(',',':')).encode()
 manifest=p/(f.name[:3]+'_preregistered_predictions.json')
 m=hashlib.sha256(manifest.read_bytes()).hexdigest() if manifest.exists() else None
 print(f.name, j.get('verdict'), 'body',hashlib.sha256(b).hexdigest()==h,'manifest',j['prereg_manifest_sha256']==m if 'prereg_manifest_sha256' in j else (j['preregistered_predictions']['file_sha256']==m if 'file_sha256' in j.get('preregistered_predictions',{}) else '-'))
