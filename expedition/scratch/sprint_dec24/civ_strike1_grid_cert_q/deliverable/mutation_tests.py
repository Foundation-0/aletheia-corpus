#!/usr/bin/env python3
"""Exercise the public verifier as a separate isolated process for every trial."""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
CASES = ("droop_safe","droop_unsafe","aware_safe","aware_unsafe","mesh4","mesh9")

def check(path, expected, mode=()):
    run = subprocess.run([sys.executable,"-I",*mode,"-B",str(BASE/"check_grid_certificate.py"),str(path),"--json"],
                         capture_output=True,timeout=30,env=dict(os.environ,CUDA_VISIBLE_DEVICES=""))
    status = json.loads(run.stdout)["status"]
    code = {"ACCEPT":0,"MATH_REJECT":1,"SCHEMA_REJECT":2,"EXEC_ERROR":3}
    if status not in expected or run.returncode!=code[status] or run.stderr:
        raise ValueError((str(path),run.returncode,run.stdout,run.stderr))
    return run.stdout

def main():
    files = sorted((BASE/"certificates").glob("*.json"))
    if sorted(CASES)!=[p.stem for p in files]:
        raise ValueError("unexpected certificate inventory")
    sources = {}
    for p in files:
        check(p,{"ACCEPT"})
        sources[p.stem] = json.loads(p.read_bytes())
    messages = [check("--all",{"ACCEPT"},mode) for mode in [(),("-O",),("-W","error")]]
    if len(set(messages))!=1:
        raise ValueError("mode disagreement")
    print("R4",hashlib.sha256(messages[0]).hexdigest(),flush=True)
    mutants = {}

    def change(label,case,path,value):
        item = copy.deepcopy(sources[case])
        target = item
        for part in path[:-1]:
            target = target[part]
        if json.dumps(target[path[-1]])==json.dumps(value):
            raise ValueError("unchanged mutant")
        target[path[-1]] = value
        mutants[label] = json.dumps(item)

    a,b,c,d,k,n = CASES
    change("collapsed Picard box",a,["fault",1,2,0],[0,0])
    change("wrong endpoint",a,["fault",0,3,1],[0,0])
    change("longer safe claim",c,["T"],"1/5")
    change("lower current threshold",a,["model","networks","post","ilim",0],"1")
    change("looser command ceiling",c,["model","pcap",0],"2")
    change("reduced damping",a,["model","sigma",0,"k",1,0],"100")
    change("wrong trip",n,["model","networks","post","open"],[7,8])
    change("forged transfer",n,["admittance","fault",1,1,1],"0")
    change("wrong conductance",k,["admittance","post",0,1,0],"1/8")
    change("oversized ellipsoid",k,["proof","rho"],"800")
    change("shrunken capture",n,["proof","rho"],"1/10000")
    change("singular metric",k,["proof","W",1],sources[k]["proof"]["W"][0])
    change("fictitious damping",n,["proof","lam"],"11")
    change("shifted pre equilibrium",n,["x0",0],[0,0])
    change("flip verdict",b,["claim"],"SAFE")
    change("early escape",b,["post"],sources[b]["post"][:50])
    change("wrong barrier",d,["proof","barrier"],"5")
    change("dropped fault segment",c,["fault"],sources[c]["fault"][1:])
    change("missing last step",a,["post"],sources[a]["post"][:10])
    change("unsafe Lyapunov level",a,["proof","level"],"1/10")
    change("wrong derivative sign",c,["proof","epsilon"],"-1/100000")
    change("wrong eigenvalue",b,["real"],"-3")
    change("speed corridor",a,["speed"],"1")
    change("negative time",a,["fault",0,0],"-1/100")
    change("reversed box",a,["fault",0,2,0],[1,-1])
    change("booleans as integers",a,["x0",1],[False,False])
    change("bad rational",a,["T"],"1/0")
    change("float token",a,["T"],1.25)
    j = next(i for i,row in enumerate(sources[c]["fault"]) if row[1]=="range")
    change("differentiate through kink",c,["fault",j,1],"series")
    src = json.dumps(sources[a])
    mutants["duplicate key"] = '{"T":"0",'+src[1:]
    mutants["extra field"] = '{"angle_limit":1,'+src[1:]
    mutants["nonfinite"] = src.replace('"111/1000"','NaN')
    with tempfile.TemporaryDirectory() as tmp:
        p = Path(tmp)/"case.json"
        check(p,{"EXEC_ERROR"})
        for label,data in mutants.items():
            p.write_text(data,encoding="ascii")
            response = json.loads(check(p,{"MATH_REJECT","SCHEMA_REJECT"}))
            print(label,response["status"],response["error"],flush=True)
    print(f"{len(files)}/{len(files)} valid, {len(mutants)}/{len(mutants)} killed, 0 false accepts, 0 crashes")

if __name__=="__main__":
    main()
