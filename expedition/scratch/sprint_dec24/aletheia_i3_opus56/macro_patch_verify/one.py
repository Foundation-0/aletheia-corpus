"""one.py REPO TEST...: the named tests of TestRealLean, side by side in one Lean pool slot."""
import sys,subprocess,time,os
repo,*tests=sys.argv[1:]; t=time.time()
flags=os.environ.get("PYFLAGS","-I -B").split()
ps=[(n,subprocess.Popen([sys.executable,*flags,f"{repo}/tests/test_hypothesis_witness_i3.py",f"TestRealLean.{n}"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)) for n in tests]
for n,p in ps:
    out=p.communicate()[0]; print("==",n,"rc",p.returncode,round(time.time()-t),"s"); print(out[-int(os.environ.get("TAIL","3500")):] if p.returncode else out.strip()[-60:])
