"""Snapshot reproduction and functional checks, separate from mathematical verification.
All generated files (including a builder copy) stay under the audit output directory.
"""
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import sys,ast,json,subprocess,shutil,copy,io,tokenize
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve()
strict='--patched' in sys.argv
modes=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
def require(b,*ctx):
    if not b:raise ValueError(ctx)
def run(py,*args):
    logs=[]
    for mode in modes:
        r=subprocess.run([sys.executable,*mode,str(py),*map(str,args)],capture_output=True,cwd=here)
        require(r.returncode in [0,1] and r.stderr==b'',str(py),mode,r.stderr)
        logs.append((r.returncode,r.stdout))
    require(len(set(logs))==1,'parity',py)
    return logs[0]
def digest(b):return sha256(b).hexdigest()
for f in sorted(src.glob('*.py')):
    raw=f.read_bytes()
    num=sum(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(raw,optimize=0)))
    nt=sum(t.type==tokenize.NAME and t.string=='assert' for t in tokenize.tokenize(io.BytesIO(raw).readline))
    require(num==nt==0,f,num,nt)
    print(f.name,'PASS assertions AST',num,'tokens',nt)
ver='verify_conj33_complete.py'
cert=Path('cert/conj33_certificate.json')
data=(src/cert).read_bytes()
J=json.loads(data)
def encode(t):return (json.dumps(t,sort_keys=True,indent=1,ensure_ascii=True)+'\n').encode()
require(encode(J)==data,'canonical')
require(J['format']=='hagihara-conj33-complete-v1' and len(J['statements'])==7,'metadata')
require(J['manifest']['checks']==['V%02d'%j for j in range(14)],'checks')
require(J['manifest']['orbits']==['O1','O2','O3','O4'],'orbits')
require(J['protocol']==dict(orbit_nmax=300,series_T_K=6,series_T_euler=5,series_T_sqrt=9),'protocol')
print('V00 metadata and canonical bytes PASS',digest(data))
with TemporaryDirectory(dir=here) as d:
    folder=Path(d)
    for f in [ver,'build_cert.py']:shutil.copyfile(src/f,folder/f)
    for mode in modes:
        r=subprocess.run([sys.executable,*mode,folder/'build_cert.py'],cwd=folder,capture_output=True)
        require(r.returncode==0 and not r.stderr and (folder/cert).read_bytes()==data,'rebuild',mode)
        (folder/cert).unlink()
    print('builder 3/3 PASS, exact bytes')
    rc,ref=run(src/ver,src/cert)
    require(rc==0 and ref.endswith(b'ACCEPT (14 checks)\n'),'reference')
    print('golden verifier 3/3 PASS',digest(ref))
    def trial(label,edits,expected):
        altered=copy.deepcopy(J)
        for kind,name,field,val in edits:
            item=next(w for w in altered[kind] if w['id']==name)
            item[field]=val
        fp=folder/'sample.json'
        fp.write_bytes(encode(altered))
        rc,out=run(src/ver,fp)
        require(rc==expected,label,rc,out)
        if not rc: require(out==ref,label,'changed stdout')
        print(label,'3/3',out.decode().splitlines()[-1])
    for name in ['W6','W12','W13']:
        trial('boolean-order-'+name,[('witnesses',name,'order',name=='W12')],int(strict))
    # A self-consistent positive-side control bearing the boundary ID.
    replacement=next(w for w in J['witnesses'] if w['id']=='W1c')
    trial('W14-replaced-with-W1c',[('witnesses','W14',k,v) for k,v in replacement.items() if k!='id'],int(strict))
    trial('W14-only-C-edited',[('witnesses','W14','data',{'C':'0','alpha3':'-4'})],1)
    trial('equivalent-orbit-rescaling',[('orbits','O1','init',['2']*3)],0)
if '--summary' in sys.argv:
    suite=here/'suite'
    r=json.loads((suite/'R4.json').read_bytes())
    require(len(r['runs'])==r['passed']==r['total']==9 and r['stdout_parity'],'R4')
    for name in [ver,'independent_recheck.py','mutation_test.py']:
        stem=Path(name).stem
        stdout=set()
        for mode,tag in zip(modes,['IB','IOB','IBWerror']):
            entry,=[t for t in r['runs'] if t['script']==name and t['mode']==' '.join(mode)]
            fp=suite/'R4_logs'/(stem+'.'+tag+'.out')
            out=fp.read_bytes()
            require(entry['exit']==entry['stderr_bytes']==len(fp.with_suffix('.err').read_bytes())==0,name)
            require(entry['stdout_sha256']==digest(out),name)
            stdout.add(out)
        require(len(stdout)==1,name,'different bytes')
        print(name,'R4 3/3 PASS',digest(out))
    H=(src/'HAGIHARA_CONJ33_COMPLETE_REPORT.md').read_text().splitlines()
    for i in range(665,673):
        file,expected=H[i-1].split(chr(96))[1::2]
        actual=digest((suite/file).read_bytes())
        print('H'+str(i),file,'PASS' if expected==actual else 'FAIL',actual)
