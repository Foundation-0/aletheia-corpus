import json,glob,numpy as np
R=sum((json.load(open(f)) for f in sorted(glob.glob('scan2.?.json'))),[])
g=np.array([np.log10(r['Jd']/r['Js']) for r in R]); print(len(R),'gain>1%%: %d  >2x: %d  >10x: %d'%((g>.0043).sum(),(g>.301).sum(),(g>1).sum()))
for i in np.argsort(-g)[:16]:
    r=R[i]; print('%.2f'%g[i],r['kind'],'lk',np.round(np.array(r['lk'])/np.log(10),1),'al %.2f de %.2f ah %.2f dh %.2f'%(r['al'],r['de'],r['ah'],r['dh']),'Js %.2g FE %.2f Jd %.2g FE %.2f'%(r['Js'],r['FEs'],r['Jd'],r['FEd']),np.round(r['xs'],2),np.round(r['xd'],2))
