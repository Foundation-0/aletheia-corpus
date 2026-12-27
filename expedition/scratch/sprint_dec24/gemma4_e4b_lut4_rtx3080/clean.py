"""Only discard files from this run after verifying the final decision and smoke."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from evidence import *
from verify import audit_data
r=read('eval_nvml_receipt.json')
audit_data(r)
win=r['decision']['winner']
check(tmp.resolve()==tmp and tmp.parent==root,'unsafe temporary directory')
check(eligibility(r['full'],r['decode'])==r['decision'],'decision')
if win:
    check(read("bytes.json")["w8_mismatches"]==0 and read("bytes.json")["w8_scale_mismatches"]==0,"W8 integrity")
    check((root/'model.safetensors').samefile(tmp/win/'model.safetensors'),'preserve selected bytes')
    check(r['smoke']['passed'] and r['smoke']['files']['model.safetensors']==r['weights'][win]['sha256'],'smoke identity')
    check(sha(root/'eval_nvml_receipt.json')==sha('eval_nvml_receipt.json'),'receipt')
    check((root/'SHA256SUMS').is_file(),'seal first')
else:
    check(set(root.iterdir())=={tmp},'no winning checkpoint')
expected={tmp/'dialogue',tmp/'ih4_exact.so',tmp/'h0'}
expected.update(tmp/f'h{start}' for start in range(512,292282,2048))
expected.update(tmp/'cal'/k for k in read('validation.json')['active'])
dirs={tmp/'cal'}
for a in ['A','B','raw']:
    dirs.add(tmp/a)
    check(sha(tmp/a/'model.safetensors')==r['weights'][a]['sha256'],'checkpoint hash')
    expected.update(tmp/a/k for k in ['model.safetensors','config.json'])
check(set(tmp.rglob('*'))==expected|dirs and all(p.is_file() and not p.is_symlink() for p in expected)
    and all(p.is_dir() and not p.is_symlink() for p in dirs),'unexpected work contents')
for file in expected: file.unlink()
for d in dirs: d.rmdir()
tmp.rmdir()
print('Temporary workspace removed. Selected',win)
