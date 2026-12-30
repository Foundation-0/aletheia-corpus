"""Collect execution receipts, then check both CLIs again in full release mode."""
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))
import verify_audit as audit
import reduction as red
from evidence import check,sha


def run(bootstrap):
    actual={}
    for name in audit.TOOLS:
        for mode,flags in audit.FLAGS.items():
            cmd=[sys.executable,*flags,name+'.py']
            if bootstrap and name=='verify_audit':
                cmd.append('--evidence')
            out=subprocess.run(cmd,stdout=subprocess.PIPE,check=True).stdout
            check(actual.setdefault(name,out)==out,'parity failed')
            if bootstrap:
                Path(f'r4/{name}.{mode}.stdout').write_bytes(out)
            print(name,mode,len(out),sha(out),flush=True)
    receipt=red.serialize(audit.parity(actual))
    if bootstrap:
        Path('R4.json').write_bytes(receipt)
    else:
        audit.compare({'R4.json':receipt})


if __name__=='__main__':
    check(sys.argv[1:] in ([],['--collect']),'arguments')
    Path('r4').mkdir(exist_ok=True)
    run(bool(sys.argv[1:]))
