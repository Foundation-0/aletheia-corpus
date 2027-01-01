import subprocess,sys,os,tempfile
O=sys.argv[1]
M={"verify_dss_criticality.py":[
("return (4 * a - 5 + 2 * s) / (4 * a)","return (4 * a - 6 + 2 * s) / (4 * a)"),("WALL = Q(5, 4)","WALL = Q(6, 5)"),
("r = Q(2) ** (4 * m - 5 * n)","r = Q(2) ** (4 * m - 6 * n)"),("e0 = 1 / (8 * C * R * R)","e0 = 1 / (7 * C * R * R)"),
("z = -sum((g[j] * q ** (j + 1)","z = -sum((g[j] * q ** j"),("right = right + p.d(0)","right = right - p.d(0)"),
("w = Q(39, 50)","w = Q(39, 40)"),("return diss > 1 and","return diss > 0 and"),("check(pos == (full == (g, b))","check(pos == (full == (b, g))")],
"verify_dss_criticality_independent.py":[
("(0, 1, diss)])","(0, 1, diss + 1)])"),("return (1 + F(3, 2) - s)","return (2 + F(3, 2) - s)"),("e = (2 * a - 3) * n","e = (2 * a - 2) * n"),
("z[k] = (z[k + 1] - g[k]) / 2","z[k] = (z[k + 1] + g[k]) / 2"),("F(201, 800), F(3, 10)","F(199, 800), F(3, 10)"),("rhs = -vort2 + Ps","rhs = -vort2 - Ps"),
("w = F(39, 50)","w = F(39, 40)"),("if b > 1 and","if b > 0 and"),("bordered","bordered"),("(char_signs(S) == (g, b))","(char_signs(S) == (b, g))")]}
k=t=0
with tempfile.TemporaryDirectory() as d:
  for f,ms in M.items():
    s=open(f"{O}/{f}").read()
    for a,b in ms:
      if s.count(a)!=1: sys.exit(("count",f,a,s.count(a)))
      if a==b: continue
      p=d+"/m.py"; open(p,"w").write(s.replace(a,b)); r=subprocess.run([sys.executable,"-I","-B",p],capture_output=True,text=True)
      t+=1; k+=r.returncode!=0; print(f[:26],"rc",r.returncode,"|",b[:45],"|",(r.stdout.strip().split("\n")[-1] or r.stderr.strip().split("\n")[-1])[:60])
print("killed",k,"of",t)
