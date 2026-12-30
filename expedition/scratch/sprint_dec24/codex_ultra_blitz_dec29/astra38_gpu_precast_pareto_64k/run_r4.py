"""Collect real subprocess receipts, then independently exercise the sealed release."""
import concurrent.futures
from hashlib import sha256
import subprocess
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify_astra38_gpu import FLAGS,TOOLS,r4,check,encode

def execute(flags,collect):
    result={}
    for tool in TOOLS:
        command=[sys.executable,*flags,tool+'.py']
        if collect and tool==TOOLS[0]:
            command.append('--core')
        p=subprocess.run(command,capture_output=True)
        check(not p.returncode and not p.stderr,(command,p.returncode,p.stderr.decode()))
        result[tool]=p.stdout
    return result

def main():
    collect=sys.argv[1:]==['--collect']
    check(collect or not sys.argv[1:],'flags')
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        results=list(pool.map(lambda f:execute(f,collect),FLAGS))
    check(results[0]==results[1]==results[2],'nonidentical output')
    evidence=encode(r4(results[0]))
    if collect:
        Path('R4.json').write_bytes(evidence)
    else:
        check(Path('R4.json').read_bytes()==evidence,'sealed audit drift')
    for k,v in results[0].items():
        print(k,len(v),'bytes, three identical stdout streams, empty stderr, SHA-256',sha256(v).hexdigest())
if __name__=='__main__':
    main()
