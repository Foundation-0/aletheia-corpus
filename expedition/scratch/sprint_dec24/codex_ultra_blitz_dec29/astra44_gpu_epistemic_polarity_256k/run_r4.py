"""Execute the audits under all three interpreters and reconcile signed-off bytes."""
import sys,os,concurrent.futures,subprocess,hashlib
from pathlib import Path
if __name__=='__main__':os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_astra44_gpu import receipts,FLAGS,TOOLS,check,encoded

def run(flags,collect):
    outputs={}
    for tool in TOOLS:
        cmd=[sys.executable,*flags,tool+'.py']
        if collect and tool==TOOLS[0]:cmd.append('--core')
        p=subprocess.run(cmd,capture_output=True,env=dict(os.environ,CUDA_VISIBLE_DEVICES='',HF_HUB_OFFLINE='1'))
        check(p.returncode==0 and not p.stderr,(cmd,p.returncode,p.stderr.decode()))
        outputs[tool]=p.stdout
    return outputs

if __name__=='__main__':
    collect=sys.argv[1:]==['--collect']
    check(collect or not sys.argv[1:],'flags')
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(lambda flags:run(flags,collect),FLAGS))
    check(results[0]==results[1]==results[2],'R4 output mismatch')
    data=encoded(receipts(results[0]))
    if collect:Path('R4.json').write_bytes(data)
    else:check(Path('R4.json').read_bytes()==data,'R4 digest mismatch')
    for k,v in results[0].items():
        print(k,'3/3, identical stdout, zero stderr, SHA256',hashlib.sha256(v).hexdigest())
