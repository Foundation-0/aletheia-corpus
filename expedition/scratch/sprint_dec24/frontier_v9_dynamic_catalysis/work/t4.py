from t3 import *
for al,de_ in ((1,15),(1,-15),(0.5,15),(0.5,-15),(2,15),(2,-15)):
  for J0 in (1e-2,1e1):
    F,F2,fr,x,x2=solve((0,0,1),al,de_,[0,0,0],J0,s=(1,al-1,-al))
    print('BIND',al,de_,J0,'line %.2f dyn %.2f free %.2f recovered %.3f'%(F,F2,fr,(F-F2)/max(F-fr,1e-9)),np.round(x,1),np.round(x2,2),flush=True)
