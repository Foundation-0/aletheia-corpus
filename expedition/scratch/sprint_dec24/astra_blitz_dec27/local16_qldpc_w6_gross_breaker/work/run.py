from pathlib import Path
import sys,json,time
sys.path.insert(0,'deliverable/src')
from construct import certify
for path in sorted(Path('work/cand').glob('*.json'),key=lambda f:int(f.stem.split('-')[2])):
 dest=Path('work/cert')/path.name
 if dest.exists():continue
 t=time.monotonic()
 tag,s,log=certify(json.loads(path.read_bytes()),'work/cpp')
 dest.write_text(s)
 dest.with_suffix('.out').write_text(tag+'\n'+log)
 obj=json.loads(s)
 print(path.stem,tag,obj['dx'],obj['dz'],round(time.monotonic()-t,2),flush=True)
