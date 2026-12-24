"""Execute each generated answer in its own mount, process and network namespaces."""
import json,re,subprocess,sys
from pathlib import Path
from decimal import Decimal
D=Path(__file__).resolve().parent
def code(text):
    block=re.search(r'```(?:python|py)?[ \t]*\r?\n(.*?)(?:```|$)',text,flags=re.I|re.S)
    return (block.group(1) if block else text).strip()
def run_fn(text,case):
    interp=Path(sys.executable).resolve()
    runtime=str(interp.parent.parent)
    flags=['-I','-B']+(['-O'] if sys.flags.optimize else [])+(['-W','error'] if 'error' in sys.warnoptions else [])
    cmd=['bwrap','--unshare-all','--die-with-parent','--new-session','--clearenv','--ro-bind','/usr/lib','/usr/lib',
         '--symlink','usr/lib','/lib','--symlink','usr/lib','/lib64','--ro-bind',runtime,runtime,
         '--ro-bind',str(D/'unit_worker.py'),'/worker.py','--dev','/dev','--tmpfs','/tmp','--chdir','/tmp',
         str(interp),*flags,'-S','/worker.py']
    payload=[code(text),case['name'],[x for x,_ in case['tests']]]
    try:
        proc=subprocess.run(cmd,input=json.dumps(payload),text=True,capture_output=True,timeout=5)
    except subprocess.TimeoutExpired:return dict(ok=False,status='timeout')
    if proc.returncode:
        if 'bwrap:' in proc.stderr:raise RuntimeError(proc.stderr)
        return dict(ok=False,status='exit '+str(proc.returncode))
    result=json.loads(proc.stdout)
    if 'error' in result:return dict(ok=False,status=result['error'])
    passed=[type(x)==type(y) and x==y for x,(_,y) in zip(result['out'],case['tests'],strict=True)]
    return dict(ok=all(passed),status='executed',passed=passed,out=result['out'])
def grade(i,r,case):
    s=' '.join(r['text'].lower().split())
    if i<4:return run_fn(r['text'],case)
    if i<7:
        numbers=re.findall(r'(?<![\w.])[+-]?(?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?(?!\w)',s)
        num=numbers[-1].replace(',','') if numbers else None
        return dict(ok=num is not None and Decimal(num)==case['target'],last=num)
    found=[k for k in case['keys'] if re.search(r'\b'+re.escape(k)+r'\b',s)]
    words=re.findall(r'\w+',s)
    grams=list(zip(words,words[1:]))
    return dict(ok=found==case['keys'],keys=found,d2=len(set(grams))/max(1,len(grams)))
if __name__=='__main__':
    for i,case in enumerate(json.loads((D/'long.json').read_text())):
        out=grade(i,dict(text=case['gold']),case)
        print(i,out)
        if not out['ok']:raise RuntimeError('reference')
