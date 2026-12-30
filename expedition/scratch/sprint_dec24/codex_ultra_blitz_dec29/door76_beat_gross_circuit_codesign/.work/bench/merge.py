from pathlib import Path
import csv,hashlib,json
out=Path('results/bench')
work=Path('.work/bench')
manifest={}
masks={}
for src in sorted(work.glob('*_*.json')):
 name,h,bits=json.loads(src.read_text())
 if name!=src.name or hashlib.sha256((out/name).read_bytes()).hexdigest()!=h or name in masks:
  raise RuntimeError(name)
 manifest[name]=h
 masks[name]=bits
if sorted(masks)!=sorted(path.name for path in out.glob('*.json')) or len(masks)!=108:
 raise RuntimeError('inventory')
with (out/'outcomes.csv').open('w',newline='') as f:
 writer=csv.writer(f,lineterminator='\n')
 writer.writerow(['cell','fail_x','fail_z','osd_x','osd_z'])
 writer.writerows([name,*masks[name]] for name in sorted(masks))
manifest['outcomes.csv']=hashlib.sha256((out/'outcomes.csv').read_bytes()).hexdigest()
(out/'replay.sha256').write_text(''.join(f'{v}  {k}\n' for k,v in sorted(manifest.items())))
print('Full replay',len(masks))
