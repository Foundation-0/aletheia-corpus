import json,glob,hashlib
from pathlib import Path
root=Path('results/frontier')
board=json.loads((root/'snapshot.json').read_bytes())
for s in ['154-6-11','180-4-14','126-12-10']:
 raw=Path(glob.glob('../door57*/.work/main/codes/'+s+'.json')[0]).read_bytes()
 c=json.loads(raw)
 if hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()!=board['main'][s]['blob']:raise ValueError(s)
 (root/(s+'.json')).write_text(json.dumps(c['checks'],separators=(',',':'))+'\n')
