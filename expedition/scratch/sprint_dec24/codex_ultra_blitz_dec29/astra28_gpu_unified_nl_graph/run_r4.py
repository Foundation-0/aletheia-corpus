"""Three isolated audit processes. Default verifies existing receipts without edits."""
from pathlib import Path
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))
import verify_audit as audit
from evidence import check,sha
import reduction as red


def run(write=False):
    outputs=[]
    for name,flags in audit.FLAGS.items():
        args=[sys.executable,*flags,'verify_audit.py']
        if write:
            args+=['--inner']
        result=subprocess.run(args,capture_output=True)
        check(result.returncode==0 and not result.stderr,result.stderr.decode(errors='replace'))
        data=result.stdout
        outputs.append(data)
        path=Path('r4',name+'.stdout')
        if write:
            path.write_bytes(data)
        check(path.read_bytes()==data,'stdout record')
    check(outputs[0] and len(set(outputs))==1,'R4 parity')
    info=audit.parity(outputs[0])
    if write:
        Path('R4.json').write_bytes(red.serialize(info))
    check(Path('R4.json').read_bytes()==red.serialize(info),'R4.json')
    print('3 identical passes',sha(outputs[0]))


if __name__=='__main__':
    run()
