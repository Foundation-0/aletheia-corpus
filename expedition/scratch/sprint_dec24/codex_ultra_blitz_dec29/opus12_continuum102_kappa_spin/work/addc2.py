import importlib.util,math
s=importlib.util.spec_from_file_location('v','../kerr_newman_kappa_spin/verify_kerr_newman_kappa_spin.py');v=importlib.util.module_from_spec(s);s.loader.exec_module(v)
def fmt(T):
    out=[]
    for (i,j),(p,q) in T.items():
        num=[str(abs(p))] if abs(p)!=1 or (i<=0 and j<=0) else []
        den=[] if q==1 else [str(q)]
        for n,e in (('r',i),('A',j)):
            if e: (num if e>0 else den).append(n if abs(e)==1 else "%s^%d"%(n,abs(e)))
        t=" ".join(num) or "1"; d=" ".join(den); d="("+d+")" if len(den)>1 else d
        out.append(("- " if p<0 else "+ ")+t+("/"+d if d else ""))
    s=" ".join(out); s=s[2:] if s[0]=="+" else s
    L=[];cur=""
    for w in s.replace(" + ","\n+ ").replace(" - ","\n- ").split("\n"):
        if len(cur)+len(w)>104: L.append(cur); cur="    "+w
        else: cur=(cur+" "+w) if cur else w
    return "\n".join(L+[cur])
print(len(v.U2),len(v.V2))
block="```text\nc2 = U + V B - c1^2/2\n\nU = %s\n\nV = %s\n```"%(fmt(v.U2),fmt(v.V2))
t=open('readme.tpl').read()
old="`c2` also has the form `U + V B`, with 21 and 19 rational terms. They are the tables `U2` and `V2` in the script."
if old not in t: raise SystemExit("anchor missing")
t=t.replace(old,"`c2` is elementary as well. The script holds the terms of `U` and `V` as the tables `U2` and `V2`.\n\n"+block); open('readme.tpl','w').write(t)
# evaluate the printed text itself
import re
def ev(line,**k):
    e=line.replace("\n"," "); e=re.sub(r"\s+"," ",e)
    e=re.sub(r"(?<=[0-9A-Za-z]) (?=[rA])","*",e).replace("^","**"); return eval(e,{},k)
for a,Q in ((.6,0.),(.3,.5),(.5,.5),(.9,.2)):
    p=v.point(a,Q); r,A=p['r'],p['A']; B=v.beta(a,r)
    print(a,Q,ev(fmt(v.U2),r=r,A=A)+ev(fmt(v.V2),r=r,A=A)*B-p['c1']**2/2,p['c2'])
