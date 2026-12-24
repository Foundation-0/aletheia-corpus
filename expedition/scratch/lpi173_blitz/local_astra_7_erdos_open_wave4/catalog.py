import re,glob,os
for f in sorted(glob.glob(os.environ['F']+'/*.lean'),key=lambda f:int(f.split('/')[-1][:-5])):
 s=open(f).read()
 for m in re.finditer(r'@\[category research open[^\]]*\].*?theorem\s+([^\s:]+)(.*?)\s*:= by\s+sorry',s,re.S):
  t=s[:m.start()].split('/--')[-1].split('-/')[0]
  print(m[1].replace('erdos_',''), ' '.join(t.split())[:200], ' '.join(m[2].split())[:220],sep=' | ')
