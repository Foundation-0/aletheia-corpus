from flat import *
import json
x=pickle.load(open('flat_None.pkl','rb')); K0=(len(x)-2)//2
y,a=solve(np.append(1,x[:K0]),np.append(0,x[K0:2*K0]),2,x[-2],x[-1],iota=.42,K=12,n=81,it=25)
json.dump(dict(description='two-field-period magnetic axis with B20 constant along the axis',nfp=2,rc=[1.]+y[:12].tolist(),zs=[0.]+y[12:24].tolist(),etabar=y[-2],B2c=y[-1]),open('../deliverable/flat_b20_axis.json','w'),indent=1)
print(a['B20var'],a['iota'],a['d2V'])
