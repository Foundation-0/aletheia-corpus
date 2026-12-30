"""Offline, CPU-only release verification. Rebuild every table from captured data."""
import sys,os,json,hashlib
from pathlib import Path
if __name__=='__main__':os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from storage import check,filehash
from dataio import encoded,match
from seal import seal
from rebuild import build

FLAGS=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
TOOLS=['verify_astra44_gpu','mutate_astra44_gpu']

def receipts(outputs):
    return {tool:[dict(flags=flags,CUDA_VISIBLE_DEVICES="",returncode=0,stderr_bytes=0,stdout=outputs[tool].decode(),stdout_bytes=len(outputs[tool]),
                      sha256=hashlib.sha256(outputs[tool]).hexdigest()) for flags in FLAGS] for tool in TOOLS}

def summary(gates):
    return f"ASTRA44 CPU reconstruction OK, decisions SHA256 {hashlib.sha256(encoded(gates)).hexdigest()}\n".encode()

def verify():
    check(os.environ.get('CUDA_VISIBLE_DEVICES')=='','CPU only')
    core=sys.argv[1:]==['--core']
    check(core or not sys.argv[1:],'flags')
    if not core:seal()
    tables,gates=build()
    z=json.loads(Path('MUTATIONS.json').read_text())
    check(z['total']==z['killed']==len(set(z['cases']))>=100 and not z['survivors'] and sum(z['families'].values())==z['total'],
          'mutations')
    out=summary(gates)
    if not core:
        import chart,publication
        mutated=f"ASTRA44 mutations {z['killed']}/{z['total']} killed, 0 survivors, {filehash('MUTATIONS.json')}\n".encode()
        match(Path('R4.json').read_bytes(),encoded(receipts(dict(zip(TOOLS,[out,mutated])))),'R4')
        match(Path('EPISTEMIC_POLARITY_256K.svg').read_bytes(),chart.render(),'figure')
        match(Path('ASTRA44_GPU_REPORT.md').read_bytes(),publication.render(),'report')
    sys.stdout.buffer.write(out)
if __name__=='__main__':verify()
