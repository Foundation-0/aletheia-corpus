from pathlib import Path
import sys,re
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from findings import render
def final():
    from inventory_check import audit
    audit()
    r=read('sealed-base.json')
    for mode in ['opt','warn']:
        check(sha('sealed-base.json')==sha('sealed-'+mode+'.json'),'analysis parity')
    for k,v in r['file_sha256'].items(): check(sha(DEST/k)==v,k)
    check(r['decode_budget_pass'],'VRAM target')
    findings=render(r)
    rx=re.compile(r'/home/|expedition/|\b(?:EXP-Q?\d+|LPI-\d+|KG-[A-Z0-9]+|SOP-\d+|CS-\d+|AUDIT-S?\d+|Wave-\d+|Pass #\d+|Portal \d+|CLAIMS-RULING|Track S\d+)\b|(?<![/A-Za-z0-9_])#[345]\d{3}\b',re.I)
    for path in DEST.iterdir():
        check(path.is_file() and not path.is_symlink(),path.name)
        if path.name=='model.safetensors':
            with path.open('rb') as f: txt=f.read(int.from_bytes(f.read(8),'little')).decode()
        else: txt=path.read_text()
        check(not rx.search(txt),f'{path.name} {rx.search(txt)}')
    check(not rx.search(json.dumps(r)),rx.search(json.dumps(r)))
    save(DEST/'eval_r1_fused_receipt.json',r)
    save('eval_r1_fused_receipt.json',r)
    Path('FINDINGS_QWEN35_9B_V2.md').write_text(findings)
    files=dict(r['file_sha256'])
    files['eval_r1_fused_receipt.json']=sha(DEST/'eval_r1_fused_receipt.json')
    check(set(files)=={p.name for p in DEST.iterdir()}-{'SHA256SUMS'},'coverage')
    (DEST/'SHA256SUMS').write_text(''.join(f'{files[k]}  {k}\n' for k in sorted(files)))
    print(findings)
if __name__=='__main__': final()
