import sys,json; sys.path.insert(0,'deliverable')
import numpy as np, coupled_ccd_solver as S, independent_verifier as V
t=np.array([0.0,.02,.1,.3,.5,.8,.95,1.0])
print('solver hbar',S.hbar(t)); print('rice       ',V.CRACK.h(t)); print('ratio-1',S.hbar(t)/V.CRACK.h(t)-1)
k=[k for k in json.load(open('work/out/results.json'))['skins'] if k['se']=='LLZO'][0]
sk=S.Skin(k['x'],k['s']); vk=V.Skin(k['x'],k['s'])
for a in (11e-6,15e-6,2e-5): print(a,sk.K(a),vk.K(a),vk.K(a)/sk.K(a)-1)
print(S.moments(), V.CRACK.m0, V.CRACK.m1)
