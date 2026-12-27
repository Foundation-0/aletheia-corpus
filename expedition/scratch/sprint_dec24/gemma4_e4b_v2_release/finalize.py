from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from findings import render
def final():
    r=read('sealed-base.json')
    for mode in ['opt','warn']:
        check(sha('sealed-base.json')==sha('sealed-'+mode+'.json'),'analysis parity')
    files=dict(r['file_sha256'])
    for k,v in files.items(): check(sha(DEST/k)==v,k)
    findings=render(r)
    check(not Path('added.weights').read_text().strip(),'review added files')
    check(not list(HERE.rglob('*.safetensors')) and not list(HERE.rglob('*.bin')) and not list(HERE.rglob('*.pt')),'weights in work directory')
    check('/home/' not in json.dumps(r) and 'expedition/' not in json.dumps(r),'paths')
    receipt='eval_r1_fused_receipt.json'
    save(DEST/receipt,r)
    save(receipt,r)
    files[receipt]=sha(DEST/receipt)
    check(set(files)=={p.name for p in DEST.iterdir()}-{'SHA256SUMS'},'coverage')
    check(all(p.is_file() and not p.is_symlink() for p in DEST.iterdir()),'regular files')
    (DEST/'SHA256SUMS').write_text(''.join(f'{files[k]}  {k}\n' for k in sorted(files)))
    Path('FINDINGS_GEMMA4_E4B_V2.md').write_text(findings)
    print(findings)
if __name__=='__main__': final()
