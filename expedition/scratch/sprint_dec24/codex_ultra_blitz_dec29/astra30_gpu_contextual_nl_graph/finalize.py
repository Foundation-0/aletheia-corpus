"""Package the study after collecting all six parity receipts."""
import os
import sys
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
sys.path.insert(0,str(ROOT))
import verify_audit as audit
import report
import reduction as red

if __name__=='__main__':
    proof={k:Path('r4',k+'.isolated.stdout').read_bytes() for k in audit.TOOLS}
    v=audit.verdict(proof)
    Path('VERDICTS.json').write_bytes(red.serialize(v))
    Path(audit.REPORT).write_text(report.render(v))
    Path('SHA256SUMS').write_bytes(audit.manifest())
    subprocess.run(['sha256sum','-c','--quiet','SHA256SUMS'],check=True)
    subprocess.run([sys.executable,'-I','-B','run_r4.py'],check=True)
