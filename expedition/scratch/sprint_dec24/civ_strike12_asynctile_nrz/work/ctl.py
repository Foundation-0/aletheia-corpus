import sys,re; sys.path.insert(0,'.')
from formal import *
from concurrent.futures import ThreadPoolExecutor
def one(top):
    text,goals=control(top)
    pre="read_verilog -sv m.sv\nhierarchy\nproc\nflatten -noscopeinfo\nopt_expr\nopt_clean\n"
    nl=load(top); cells=[c for c in nl["cells"] if "u_ctl." in c[1] or "u_en" in c[1]]
    names=[c[1].split("u_ctl.")[-1] for c in cells]
    log,_=yosys(pre+"sat -set ok 0 -set g1 1 -set g2 1 -set g3 1 -show q -show q_n -show ra,rb,tnz,seen,nz,inv_n,prop,p_ack,p_kind,p_zero,p_once,p_sel,p_hazard,p_live,tnz_n,nz_n,ra_n,rb_n ctl\n",{"m.sv":text})
    out=[top]
    if "model found" in log and "no model found" not in log:
        v={m[0]:m[1] for m in re.findall(r"\\(\w+) .* ([01]+)\s*$",log,re.M)}
        q,qn=v.pop("q")[::-1],v.pop("q_n")[::-1]
        out.append(str({k:x for k,x in v.items()}))
        ch=lambda s,nm:"".join(s[i] for i in sorted((i for i,x in enumerate(names) if x.startswith(nm+".c[")),key=lambda i:int(names[i].split("[")[1].split("]")[0])))
        for s in(q,qn): out.append(" ".join(f"{x}={s[i]}" for i,x in enumerate(names) if ".c[" not in x)+" | "+" ".join(k+":"+ch(s,k) for k in("u_nz","u_dly","u_hold","u_zhold")))
    else: out+= [log[-300:]] if "no model" not in log else ["PROVED"]
    if "PROVED" in out: out.append(str(sat(text,goals)))
    return "\n".join(out)
with ThreadPoolExecutor(2) as ex:
    for r in ex.map(one,ASYNC): print(r)
