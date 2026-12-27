import sys,json,re; sys.path.insert(0,'../deliverable')
src=open('../deliverable/independent_verifier.py').read()
src=src.replace("        alive[e] = False\n","        alive[e] = False\n        print('  per', 'heavy' if heavy[e] else 'thin ', 'K/rho %.3f'%(out[-1][0]*10), 'mid x-right %.2f x-left %.2f'%(np.mod(F.X[F.a[e],0]+.5*F.r[e,0],W)-right, np.mod(F.X[F.a[e],0]+.5*F.r[e,0],W)-left),'y %.2f'%(y0[e]+.5*F.r[e,1]),'tips',np.round(np.array(tips)-[left,right],2),'ncut',int((~alive).sum()))\n",1)
ns={'__name__':'x'}; exec(compile(src,'v','exec'),ns)
d=json.load(open('../deliverable/results.json')); c={x['key']:x for x in d['cells']}['braced 0.2@0.1']
print('initial'); r=ns['cracked'](c,36,36,12,0); print(r)
s=open('../deliverable/kfield.py').read().replace("            gone.append(e)\n            lost","            print('  kf ', 'heavy' if heavy[e] else 'thin ', 'K/rho %.3f'%(10/s[e]), 'mid x %.2f'%mid[e],'y %.2f'%(.5*(self.P[self.a[e],1]+self.P[self.b[e],1])),'tip %.2f'%tip)\n            gone.append(e)\n            lost",1)
import types; m=types.ModuleType('kfield'); exec(compile(s,'k','exec'),m.__dict__); sys.modules['kfield']=m
import run_all; run_all.task_K('braced 0.2',.1,32.,0,0.,0.,0)
