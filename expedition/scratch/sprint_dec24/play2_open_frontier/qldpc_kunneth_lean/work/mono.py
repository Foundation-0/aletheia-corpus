import re,sys,json,subprocess,os
mods="Algebra Linear Poly Euclid Cyclic LiftedProduct Bicycle Layered Hypergraph Smith Instances".split()
def gen():
    out=[]; m=[]
    for k in mods:
        for i,l in enumerate(open(f"QldpcKunneth/{k}.lean").read().split("\n"),1):
            if l.startswith("import "): l=""
            out.append(l); m.append((k,i))
    open("../work/Mono.lean","w").write("\n".join(out)+"\n")
    json.dump(m,open("../work/mono.json","w"))
def mp(t):
    m=json.load(open("../work/mono.json"))
    return re.sub(r"\.\./work/Mono\.lean:(\d+):(\d+)",lambda x:"%s:%d:%s"%(*m[min(int(x[1])-1,len(m)-1)],x[2]),t)
LINT=re.compile(r"(\w+):\d+:\d+: \w+: automatically included section variable\(s\) unused in theorem `([^`]+)`:\n((?:  .*\n)+)")
def autofix(t):
    n=0
    for mod,name,insts in LINT.findall(t):
        ins=" ".join(x.strip() for x in insts.strip().split("\n") if x.strip().startswith("["))
        if not ins: continue
        p=f"QldpcKunneth/{mod}.lean"; s=open(p).read(); parts=name.split(".")
        for i in range(len(parts)):
            q=re.search(r"^theorem "+re.escape(".".join(parts[i:]))+r"(?=[\s:{(\[])",s,re.M)
            if q: break
        else: print("NOFIX",name); continue
        i=q.start()
        if s[:i].rstrip().endswith("-/"): i=s[:i].rindex("/--")
        s=s[:i]+"omit "+ins+" in\n"+s[i:]; open(p,"w").write(s); n+=1
    return n
def lean():
    r=subprocess.run("lean -DautoImplicit=false ../work/Mono.lean",shell=True,capture_output=True,text=True)
    return mp(r.stdout+r.stderr)
if sys.argv[1]=="gen": gen()
else:
    t=mp(sys.stdin.read()); log=""
    for _ in range(3):
        n=autofix(t); log+=f"[autofix {n}]\n"
        if n==0: break
        gen(); t=lean()
    print(log+t)
    if "error" not in t:
        r=subprocess.run("time lake build --wfail 2>&1 | grep -v '^trace'",shell=True,capture_output=True,text=True,executable="/bin/bash")
        print("=== LAKE\n"+r.stdout[-6000:]+r.stderr[-300:])
