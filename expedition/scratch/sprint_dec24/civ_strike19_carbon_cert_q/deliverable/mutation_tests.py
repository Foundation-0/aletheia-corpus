"""Re-signed answer mutations, independent of the release file checksums."""

import multiprocessing
import os
import sys
from collections import Counter
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE)
import carbon_engine as E
import verify_carbon_certs as V


def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)


def edit(obj,path,value):
    # Copy only the ancestors. No original row is edited in place.
    if not path:
        return value
    clone = obj.copy()
    clone[path[0]] = edit(obj[path[0]],path[1:],value)
    return clone


def sign(c):
    return dict(c,sha256=V.seal({k:v for k,v in c.items() if k!="sha256"}))


def numeric(x):
    if isinstance(x,dict):
        for k,v in x.items():
            for path,y in numeric(v):
                yield (k,)+path,y
    elif isinstance(x,list):
        for i,v in enumerate(x):
            for path,y in numeric(v):
                yield (i,)+path,y
    else:
        yield (),x


def changed(x):
    return x+1 if type(x) is int else str(F(x)*F(11,8) if F(x) else F(1,8))


def cases(bundle):
    for i,name in enumerate(V.NAMES):
        c = bundle[name]
        a = c["claims"]
        for path,x in numeric(a):
            # Hit every cell, each measured quantity, each hot branch and
            # every ratio. Include plausible but false one-sided bounds.
            if path[0]=="cells" and i==2:
                if path[1] not in (0,18,49) and path[2]!="elec_max":
                    continue
            if path[0]=="staged_eq_max" and path[1]%5:
                continue
            target = str(F(x)+F(1,25)) if path[-1]=="saving_eq_min" else changed(x)
            yield i,"claim",edit(c,("claims",)+path,target)
            if i<2 and type(x) is str:
                yield i,"claim",edit(c,("claims",)+path,str(F(x)*F(7,8)))
        for k in ("limits","physics","zones","scenario"):
            leaves = list(numeric(c[k]))
            for path,x in leaves[::4]:
                yield i,"model",edit(c,(k,)+path,changed(x))
        for field in ("limits","zones","claims","physics","scenario"):
            yield i,"schema",{k:v for k,v in c.items() if k!=field}
        yield i,"schema",dict(c,claims=dict(a,unchecked="5"))
        yield i,"schema",dict(c,extra={})
        first = next(p for p,v in numeric(a) if type(v) is str)
        for bad in ("2/2","1/0",True,None,"1e9999","NaN",1):
            yield i,"encoding",edit(c,("claims",)+first,bad)
        if i>=2:
            rows = a["cells"]
            for idx in (0,len(rows)//2,len(rows)-1):
                yield i,"partition",edit(c,("claims","cells"),rows[:idx]+rows[idx+1:])
            yield i,"partition",edit(c,("claims","cells",2),rows[1])
            yield i,"partition",edit(c,("claims","cells"),[rows[1],rows[0]]+rows[2:])
            for val in (False,"0",-1):
                yield i,"partition",edit(c,("claims","cells",0,"cell",0),val)
    c = bundle[V.NAMES[2]]
    for k in ("T_amb","RH","leak"):
        for j in (0,1,-1):
            yield 2,"model",edit(c,("scenario",k,j),c["scenario"][k][2 if j==0 else 0])
    f = bundle[V.NAMES[3]]
    for k,x in (("T_des",["70","110","0"]),("p_des",["3/2","1","100"]),("recup_max","1")):
        yield 3,"model",edit(f,("scenario","design",k),x)


SAB = ("no oxidation heat","one zone","activation reversed","no water duty",
       "free recovery","loss-free floor","ignored cell","unlimited recovery")


def corrupt(kind):
    """Run isolated faulty solvers. An exception fails the suite."""
    if kind=="no oxidation heat":
        saved = E.OneSided.prep
        def without_heat(t,st):
            q = saved(t,st)
            q["ThA"]=q["ThD"]=(0,0)
            return q
        E.OneSided.prep = without_heat
    elif kind=="one zone":
        E.ZONES=E.enc(E.lumped(E.dec(E.ZONES)))
    elif kind=="activation reversed":
        orig=E.Arr.bounds
        def backwards(self,t,hi):
            # Take a colder lower envelope as the upper rate.
            if hi and self.sgn==1 and self.er>10000:
                return orig(self,t-5*E.S,False)
            return orig(self,t,hi)
        E.Arr.bounds=backwards
    elif kind in ("no water duty","free recovery"):
        if kind=="no water duty":
            E.latent_heat=lambda h,m:F(0)
        else:
            E.C3["staged"]["eta_rec"]="1"
        v=E.cell_job((0,0,0))
        return 2,("claims","cells",0,"staged_th_max"),str(v["staged_th_max"])
    elif kind=="loss-free floor":
        E.PHYS["C_dry"]=E.PHYS["C_shell"]="0"
        return 3,("claims","cells",24,"floor_min"),str(E.floor_job((4,4))["floor_min"])
    elif kind=="unlimited recovery":
        E.C4["recup_max"]="1"
        return 3,("claims","cells",20,"floor_min"),str(E.floor_job((4,0))["floor_min"])
    elif kind=="ignored cell":
        rows = E.slice_job((0,0))
        return 2,("claims","cells"),E.enc(rows[1:])
    else:
        raise RuntimeError(kind)
    return 1,("claims","safe"),E.enc(E.job_hot("safe"))


def rejected(c,pins):
    try:
        V.verify(c,pins)
    except V.Reject as e:
        return str(e)
    return None


def controls(bundle,pins):
    # With the test digest explicitly trusted, the same false witness must
    # pass when just its intended proof check is disconnected.
    trials = [(0,("coupled_mean","T_mean_max"),"94"),
              (1,("safe","D_max"),"1/100000"),
              (2,("cells",0,"elec_max"),"1"),
              (3,("cells",5,"separation_work_min"),"1/100")]
    count=0
    for i,path,value in trials:
        c=sign(edit(bundle[V.NAMES[i]],("claims",)+path,value))
        local=dict(pins,**{c["name"]:c["sha256"]})
        for mode in (local,None):
            reason=rejected(c,mode)
            require(reason and "claim" in reason,"wrong numerical rejection")
            saved=V.bound
            try:
                V.bound=lambda *args:None
                require(rejected(c,mode) is None,"disabled bound still rejected")
            finally:
                V.bound=saved
            require(rejected(c,mode)==reason,"bound restoration")
            count+=1
    # A digest-only mutation cannot be re-signed without undoing the fault.
    # Exercise this separately under each policy.
    for i,name in enumerate(V.NAMES):
        clean=bundle[name]
        stale=dict(clean,sha256="0"*64)
        for mode in (pins,None):
            require(rejected(stale,mode)=="digest","digest bypass")
            saved=V.seal
            try:
                V.seal=lambda body:stale["sha256"] if "claims" in body else saved(body)
                require(rejected(stale,mode)==("pinned digest" if mode else None),"seal fault")
            finally:
                V.seal=saved
            require(rejected(clean,mode) is None,"positive control failed")
            count+=1
    for bad in ('{"a":1,"a":2}',"NaN","Infinity","1.5","1e9"):
        try:
            V.decode(bad)
        except V.Reject:
            continue
        raise RuntimeError("JSON accepted "+bad)
    return count


def main():
    base=os.path.join(HERE,"certs")
    bundle,p=V.load(base),V.load_pins(base)
    V.audit(bundle,p)
    pins=p["certs"]
    with multiprocessing.get_context("fork").Pool(len(SAB),maxtasksperchild=1) as pool:
        pending=pool.map_async(corrupt,SAB,chunksize=1)
        seen=set()
        tally=Counter()
        by_cert=Counter()
        def check(i,group,bad):
            c=sign(bad)
            key=c["sha256"]
            require(key not in seen and key!=pins[V.NAMES[i]],"duplicate or empty mutation "+group)
            seen.add(key)
            r=rejected(c,pins)
            require(r in ("pinned digest","schema"),"pinned survivor "+group)
            why=rejected(c,None)
            require(why and "digest" not in why,"unpinned survivor "+group+" "+key)
            if group=="model":
                require(why=="problem statement changed","model pin bypass")
            if group in SAB:
                require("claim" in why or why in ("cell list","floor summary"),"wrong sabotage rejection "+why)
            tally["sabotage" if group in SAB else group]+=1
            by_cert[i]+=1
        for case in cases(bundle):
            check(*case)
        for kind,(i,path,x) in zip(SAB,pending.get()):
            check(i,kind,edit(bundle[V.NAMES[i]],path,x))
    n=len(seen)
    require(n>=180 and tally["claim"]>=180 and len(by_cert)==4,"coverage")
    faults=controls(bundle,pins)
    print("distinct",n,"pinned kills",n,"unpinned kills",n,"survivors 0")
    print("per certificate",*[by_cert[i] for i in range(4)])
    print("categories",dict(sorted(tally.items())))
    print("verifier controls",faults,"JSON controls 5")
    return 0


if __name__=="__main__":
    sys.exit(main())
