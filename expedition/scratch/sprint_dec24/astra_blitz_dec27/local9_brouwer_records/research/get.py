import re,os,subprocess
for d,lst in [(10,[7,8]),(8,[7,6]),(6,[5])]:
 for w in lst:
  for name in re.findall('href="cwc/d%d/(a[0-9]+\\.%d\\.%d\\.[0-9]+H)"'%(d,d,w),open('Andw.html').read()):
   n=int(name.split('.')[0][1:])
   if not 29<=n<=52 or (d==8 and w==7 and n in (45,46,47)) or os.path.exists(name):continue
   r=subprocess.run(['curl','-fsSL','--max-time','12',f'https://aeb.win.tue.nl/codes/cwc/d{d}/{name}','-o',name])
   if r.returncode==0:print(name,flush=True)
