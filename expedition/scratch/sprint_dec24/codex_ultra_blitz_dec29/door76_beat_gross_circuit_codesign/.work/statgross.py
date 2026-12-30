from distance import *
c,t,p=read('144-12-12')
for side in 'XZ':
 F,stat=run(sector(c,t,p,side,True)[0],12,0)
 print(stat, len(F),flush=True)
 Path('.work/min'+side).write_text(json.dumps(F))
