import numpy as np, time
from common import *
import highspy
S=slices(0); R=[mrank(mat(S,x)) for x in range(256)]
par=[bin(i).count('1')&1 for i in range(256)]
h=highspy.Highs(); h.setOptionValue('output_flag',True); h.setOptionValue('time_limit',600.0)
inf=highspy.kHighsInf
for a in range(1,256): h.addVar(0,16); 
for a in range(255): h.changeColIntegrality(a,highspy.HighsVarType.kInteger)
for x in range(1,256):
    idx=[a-1 for a in range(1,256) if par[a&x]]; h.addRow(R[x],inf,len(idx),np.array(idx,dtype=np.int32),np.ones(len(idx)))
h.addRow(0,15,255,np.arange(255,dtype=np.int32),np.ones(255))
t=time.time(); h.run(); print(h.modelStatusToString(h.getModelStatus()), time.time()-t)
print(h.getInfo().mip_node_count)
