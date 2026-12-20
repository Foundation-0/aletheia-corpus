import ast
import hashlib
import json
from pathlib import Path
from statistics import mean
def check(ok,detail):
    if not ok:
        raise ValueError(detail)
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
p=Path("scripts/probe_w14a_unembed_scalpel_and_q_inversion.py")
count=sum(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_text())))
print("AST Assert", count)
check(count==0,"AST")
file=Path("w14a_results.json")
d=json.loads(file.read_text())
check(digest(p)==d["script_sha256"] and digest(Path("w13a_results.json"))==d["prior_sha256"],"hashes")
check(file.read_text()==json.dumps(d,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n","canonical")
ref=json.loads(Path("w13a_results.json").read_text())
n=0
for m,a in d["models"].items():
    check(a["spaces"]["ranks"]==dict(both=30,digit=10,word=20,joint=60),m)
    truth=[a["spaces"]["digit"][j] for j in d["targets"]]
    q=a["q"]
    for label,ix in dict(**d["panels"],focus=d["focus"]).items():
        for k,t in q["raw"].items():
            b=q["panels"][label][k]
            check(b["correct"]==sum(t["top"][i]==truth[i] for i in ix),k)
            check(all((t["top"][i]==truth[i])==(t["margin"][i]>0) for i in ix),k)
            for field in ["margin","logp","vs_one"]:
                check(abs(mean(t[field][i]-q["raw"]["native"][field][i] for i in ix)-b["delta_"+field])<1e-9,field)
    if m=="Q":
        check(len(q["flips"])==7 and all(t["gained"] and t["before"]=="1" for t in q["flips"]),"Q")
        for j,key in enumerate(["native","delete"]):
            for s,i in enumerate(d["panels"]["SUB"]):
                check(abs(q["lens"]["margin"][-1][j][s]-q["raw"][key]["margin"][i])<.0005,"lens")
        continue
    e=a["E1"]
    check(len(e["tests"])==12,"tests")
    for name,t in e["tests"].items():
        recipient,panel=name.split("_to_")[1].split("_")
        fixed=len(recipient)==2
        owners,src,tgt,wrong=d["fixed_swaps" if fixed else "swaps"][panel]
        code=a["spaces"]["digit"] if recipient.endswith("D") else a["spaces"]["word"][10 if fixed else 0:][:10]
        clean=[e["native"][recipient]["top"][i]==code[s] for i,s in zip(owners,src)]
        for tag,cuts in t.items():
            if tag=="energy":
                for k,v in cuts["fractions"].items():
                    check(abs(sum(x*y for x,y in zip(v,cuts["total"]))/sum(cuts["total"])-cuts["pooled"][k])<1e-10,k)
                continue
            check(list(map(float,cuts))==(d["gains"] if fixed else [1.]),name)
            for gain,b in cuts.items():
                for mode,r in b.items():
                    hits=[j==code[s] for j,s in zip(r["top"],tgt)]
                    check(sum(hits)==r["hits"] and sum(c and h for c,h in zip(clean,hits))==r["from_correct"],name)
                    check(abs(mean(r["margins"])-r["margin"])<1e-9,mode)
                    n+=len(hits)
        if name!="D_ADD_to_D_SUB" and not fixed:
            old=ref["models"][m]["E2"]["digit" if recipient=="D" else "word"]["steps"]["h23"][("DIGIT" if recipient=="D" else "WORD")+"_"+panel]["donor"]
            check(old["top"]==t["h23"]["1.0"]["full"]["top"],"W13 donor replay")
print("Verified",n,"patch rows and W13 replay",digest(file))
