#!/usr/bin/env python3
"""Adversarial certificate tests. Each altered byte sequence goes through both modes."""
import ast
from collections import Counter
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("checker",ROOT/"verify_desal_certs.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)
NAMES = tuple(checker.PINS)
GRID = 2**24


def hygiene():
    for path in sorted(ROOT.glob("*.py")):
        tree = ast.parse(path.read_bytes())
        for n in ast.walk(tree):
            if isinstance(n,ast.Assert) or (isinstance(n,ast.Constant) and
                    type(n.value) not in (str,bytes,int,bool,type(None))):
                raise RuntimeError((path.name,n.lineno))
            if isinstance(n,ast.Name) and n.id in ("float","complex","eval","exec"):
                raise RuntimeError((path.name,n.lineno))
            if isinstance(n,ast.Attribute) and n.attr in ("exp","from_float"):
                raise RuntimeError((path.name,n.lineno))
            if path.name=="verify_desal_certs.py" and isinstance(n,(ast.Import,ast.ImportFrom)):
                names = [n.module] if isinstance(n,ast.ImportFrom) else [a.name for a in n.names]
                if any(name not in {"argparse","fractions","functools","hashlib","json","math","pathlib","re","sys"}
                       for name in names):
                    raise RuntimeError(("checker dependency",names))
    print("PASS source hygiene",flush=True)


def dump(d):
    return json.dumps(d,separators=(",",":"),sort_keys=True).encode("ascii")


def signed(d):
    payload = {k:v for k,v in d.items() if k!="sha256"}
    return dump(dict(payload,sha256=sha256(dump(payload)).hexdigest()))+b"\n"


def expect(name,raw,pinned,want,case):
    try:
        checker.replay(name,raw,pinned)
    except checker.Invalid as error:
        got = str(error)
    else:
        got = "accepted"
    if got != want:
        raise RuntimeError((name,case,"pinned" if pinned else "unpinned",want,got))


class Attacks:
    def __init__(self):
        self.seen = set()
        self.reasons = Counter()
        self.results = sha256()

    def check(self,raw,why,case,pin="pin"):
        key = sha256(raw).digest()
        if key in self.seen or raw == self.raw:
            raise RuntimeError(("duplicate",case))
        self.seen.add(key)
        for pinned,want in ((True,pin),(False,why)):
            if want=="accepted":
                raise RuntimeError("positive outcome in negative set")
            expect(self.name,raw,pinned,want,case)
            self.results.update(key+bytes([pinned])+want.encode("ascii"))
        self.reasons[why] += 1

    def bind(self,i):
        self.name = NAMES[i-1]
        self.raw = (ROOT/"certs"/(self.name+".json")).read_bytes()
        self.doc = json.loads(self.raw)
        if signed(self.doc)!=self.raw:
            raise RuntimeError("release encoding")
        return self.doc["body"]

    def change(self,where,k,new,reason):
        old = where[k]
        try:
            where[k] = new
            altered = signed(self.doc)
        finally:
            where[k] = old
        self.check(altered,reason,(k,new if type(new) in (int,str) else reason))

    def controls(self):
        a = self.bind(1)["average"]["cell"]
        for pinned in (True,False):
            expect(self.name,self.raw,pinned,"accepted","pristine")
            expect(self.name,b" "+self.raw,pinned,"accepted","whitespace")
        # A still valid outward bound must survive proof replay only.
        a["dp"][0] += 1
        equivalent = signed(self.doc)
        expect(self.name,equivalent,True,"pin","release identity")
        expect(self.name,equivalent,False,"accepted","valid slack")
        print("PASS controls (pristine, whitespace, wider valid bound)",flush=True)

    def syntax(self):
        self.bind(1)
        for bad,reason in (
            (self.raw.replace(b'"N":8',b'"N":7'),"digest"),
            (dump(dict(self.doc,sha256="0"*64)),"digest"),
            (dump(dict(self.doc,certificate=NAMES[2])),"certificate name"),
            (self.raw.replace(b'"N":8',b'"N":8,"N":8'),"duplicate key"),
            (self.raw.replace(b'"N":8',b'"N":8.0'),"number type"),
            (self.raw.replace(b'"N":8',b'"N":NaN'),"number type"),
            (self.raw.replace(b'"N":8',b'"N":1e3'),"number type"),
            (self.raw[:300],"malformed"),
            (self.raw+b"{}","malformed"),
            (dump(dict(self.doc,extra=1)),"envelope")):
            self.check(bad,reason,"wire format",reason)
        self.change(self.doc["constants"],"N",True,"scalar type")
        self.change(self.doc["constants"],"area",None,"scalar type")
        for k,v in self.doc["constants"].items():
            new = {"J_max":"35","c_scale_40C":"100","ndp_min":"0","eta_px":"1",
                   "permeate_tds_max":"1","kappa":"0","px_lubrication":"0",
                   "osmotic":"7/10","B_over_A":"0","dp_max":"2","N":7,"grid":GRID//2}.get(k,"0")
            if v==new:
                raise RuntimeError("unchanged constant")
            self.change(self.doc["constants"],k,new,"constants")

    def elements(self):
        a = self.bind(1)["average"]
        c = a["cell"]
        mutate = self.change
        tags = {"J":("low J residual","high J residual"),"cw":("wall",)*2,
                "ndp":("driving pressure",)*2,"beta":("polarization",)*2,
                "loss":("salt passage",)*2}
        for key,why in tags.items():
            for i in range(8):
                for side in (0,1):
                    mutate(c[key][side],i,c[key][1-side][i],why[side])
        for i in range(8):
            mutate(c["dp"],i,c["dp"][i]-1,"spacer")
        for tag,delta in (("qa",5),("qb",-5),("qc",5),("qd",-5)):
            for i,n in enumerate(c[tag]):
                mutate(c[tag],i,n+delta,tag+" residual")
        for layer in c["prior"]:
            for key,why in tags.items():
                mutate(layer[key][1],0,layer[key][0][0],why[1])
            for tag,delta in (("qa",5),("qb",-5),("qc",5),("qd",-5)):
                mutate(layer[tag],2,layer[tag][2]+delta,tag+" residual")
        mutate(c,"prior",[],"layers")
        mutate(c,"prior",c["prior"][1:],"qa residual")
        mutate(c,"cp",c["cp"]-1,"product")
        mutate(c,"sec",[c["sec"][0]//2,c["sec"][1]//2],"energy")
        mutate(c["sec"],0,c["sec"][0]+1,"energy")
        mutate(c["sec"],1,c["sec"][1]-1,"energy")
        mutate(c["qa"],7,5*GRID,"shoot bracket")
        mutate(c,"P",c["P"][::-1],"order")
        mutate(c["P"],0,c["P"][1],"qa residual")
        mutate(c["P"],1,c["P"][0],"qb residual")
        mutate(c,"qd",c["qd"][:-1],"length")
        mutate(c["cw"][0],0,-1,"grid")
        mutate(c["J"][0],0,c["J"][1][0]+1,"J order")
        mutate(a,"at",["42","31","0"],"point inputs")
        mutate(a,"recovery","9/20","recovery")
        mutate(a["design"]["A"],0,"1","design")
        mutate(a,"violations",a["violations"][:-1],"blind violations")
        for key in a["textbook"]:
            mutate(a["textbook"],key,"unsafe" if key=="verdict" else "0","calculator "+key)

    def rays(self):
        a = self.bind(2)
        for ray in a["rays"].values():
            self.change(ray,"from",ray["to"],"ray inputs")
            self.change(ray,"relative_width","0","relative width")
            self.change(ray,"safe_to","1/10","cliff width")
            self.change(ray,"unsafe_from","1","cliff width")
            self.change(ray["safe"],"tree",0,"coverage")
            self.change(ray["unsafe"]["cells"][0],"violation",["pinch",6],"ray violation")
        first = a["rays"]["combined"]
        self.change(first,"safe_to","01/8","canonical rational")
        self.change(first,"unsafe_from","1/0","rational")
        safe = first["safe"]["cells"][0]
        self.change(safe,"cp",GRID,"product limit")
        self.change(safe["dp"],7,2*GRID,"drop limit")
        self.change(safe["ndp"][0],7,0,"pinch limit")
        self.change(safe["J"][1],0,35*GRID,"polarization")
        self.change(safe["cw"][1],7,100*GRID,"salt passage")
        self.change(first["safe"]["tree"],0,1,"split axis")

    def comparison(self):
        a = self.bind(3)
        self.change(a["box"][0],0,"38","uncertainty box")
        self.change(a["box"][1],1,"27","uncertainty box")
        self.change(a["box"][2],1,"1/20","uncertainty box")
        self.change(a["designs"]["staged_booster"]["boost"],4,"0","design")
        self.change(a["designs"]["uniform"]["A"],1,"9/5","design")
        self.change(a["cells"],"uniform",a["cells"]["uniform"][1:],"paired cells")
        self.change(a,"tree",0,"coverage")
        self.change(a["tree"],0,3,"split axis")
        self.change(a["tree"],1,1,"leaf index")
        self.change(a["points"]["overboost_nominal"],"uncapped_sec",[0,0],"throttling")
        x,y = [a["cells"][k][0] for k in ("uniform","staged_booster")]
        self.change(x["sec"],0,y["sec"][1],"pointwise SEC")
        self.change(y["dp"],1,0,"spacer")
        self.change(x["loss"][1],0,0,"loss order")
        self.change(y["beta"][0],0,y["beta"][1][0],"polarization")
        self.change(a["claims"],"everywhere_cut_booster","1/10","comparison claims")

    def floors(self):
        a = self.bind(4)
        self.change(a,"A_max","3","floor class")
        self.change(a["groups"][2],1,7,"floor class")
        self.change(a,"boost_cap","8","floor class")
        w = a["points"]["nominal"]
        for key,value,why in (
                ("ln","3/5","logarithm"),("gibbs","1","Gibbs"),("beta","6/5","Jensen"),
                ("mu","2","dual prices"),("nu","-1","dual prices"),("sec","2","analytic floor")):
            self.change(w["analytic"],key,value,why)
        self.change(w,"floor","1","strengthening")
        self.change(w,"floor","2","gap size")
        self.change(w["head"],"P",70*GRID,"floor residual")
        self.change(w["head"]["q"],7,5*GRID,"insufficient head")
        self.change(w["head"]["q"],1,w["head"]["q"][1]+100,"floor residual")
        self.change(w,"leaves",w["leaves"][:-1],"coverage")
        self.change(w["leaves"],0,0,"linear floor")
        self.change(w["tree"],0,7,"split axis")
        for key in ("design","best_found"):
            self.change(w,"relative_gap_"+key,"0","relative gap")
            self.change(w["gap_"+key],0,"0","absolute gap")
        leaf = w["leaves"][0]
        self.change(leaf,"P",leaf["P"][::-1],"order")
        for k in ("q","q2"):
            self.change(leaf[k],0,11*GRID,"floor flow")
            for i in (1,3,5,6):
                self.change(leaf[k],i,leaf[k][i]+100,"floor residual")
        self.change(leaf,"P",[50*GRID,50*GRID],"high head cost")
        self.change(leaf["P"],0,50*GRID,"middle cost")

    def run(self):
        self.controls()
        for group in (self.syntax,self.elements,self.rays,self.comparison,self.floors):
            group()
            print("PASS",group.__name__,len(self.seen),"cumulative",flush=True)
        n = len(self.seen)
        if n < 150 or sum(self.reasons.values())!=n:
            raise RuntimeError("insufficient distinct checks")
        print("PASS pinned",n,"unpinned",n,"exact reasons",len(self.reasons),"survivors 0")
        print("outcomes",self.results.hexdigest())


if __name__=="__main__":
    hygiene()
    Attacks().run()
