import re, pathlib,subprocess,time
p=pathlib.Path('sources')
for w, ns in ((7,[55,54,53,51,50,61,60,59,58,57,63,62,49,48]),(8,[46,44,41,45,42,37,38,39,36,35,33,32,47,48,49,50,51,52,53,54,55,57,58,59,60,61,62,63,64]), (7,range(33,48))):
 for n in ns:
  f=re.findall(r'href="cwc/d10/((?:a%d\.10\.%d\.\d+H|i%d\.%d))"'%(n,w,n,w), (p/'Andw').read_text())
  if not f or (p/f[0]).exists(): continue
  f=f[0]
  r=subprocess.run(['curl','--max-time','10','-fsSL','https://aeb.win.tue.nl/codes/cwc/d10/'+f,'-o',str(p/f)])
  print(f, r.returncode,flush=True)
  time.sleep(0.25)
