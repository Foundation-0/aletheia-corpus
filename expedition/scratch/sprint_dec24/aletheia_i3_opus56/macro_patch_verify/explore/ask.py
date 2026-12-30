"""ask.py OUT LIB(0/1) MODULE...: compiles PROBE and puts no scanned claims to it, so every proposition shows how it is classified."""
import sys,json,subprocess,os,time
sys.path.insert(0,os.environ["R"])
from aletheia import hypothesis_witness as hw
out,lib,*mods=sys.argv[1:]
import tempfile
d=tempfile.mkdtemp(); p=d+"/P.lean"; text=hw.PROBE
if os.environ.get("UNRANGED"):
    a="      if byHand then return false\n"; assert text.count(a)==1; text=text.replace(a,"      if byHand then return true\n")
open(p,"w").write(text)
b=os.path.expanduser
pk=[(n,x) for n,q in (("Mathlib","mathlib"),("Batteries","batteries"),("Aesop","aesop"),("Qq","Qq"),("Plausible","plausible"),("ProofWidgets","proofwidgets")) for x in [b(f"~/sgbuild.zfRyEk/{q}/.lake/build/lib/lean")]] if lib=="1" else []
json.dump({"modules":mods,"claims":[],"suffix":"_satisfiable_witness","packages":pk},open(d+"/r.json","w"))
t=time.time(); r=subprocess.run(["lean","--run",p,d+"/r.json"],capture_output=True,text=True)
open(out,"w").write(r.stdout); print(out,"rc",r.returncode,round(time.time()-t,1),"s",r.stderr[-1500:],r.stdout[-300:] if r.returncode else "")
