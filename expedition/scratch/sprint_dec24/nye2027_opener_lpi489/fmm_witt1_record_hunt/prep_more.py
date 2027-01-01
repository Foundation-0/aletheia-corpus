from pathlib import Path
import json
for f in sorted([Path('drop/pilot_r95.json'),*Path('drop/hits').glob('*_r95.json'),*Path('descent').glob('w17_r*.json')]):
    data=json.loads(f.read_text())
    h=data['terms_bitmasks']
    out=Path("descent" if 'descent' in str(f) else "proofs")/(f.stem+'.in')
    out.write_text(f'{len(h)} 25 25 25\n'+''.join('%d %d %d\n'%tuple(t) for t in h))
