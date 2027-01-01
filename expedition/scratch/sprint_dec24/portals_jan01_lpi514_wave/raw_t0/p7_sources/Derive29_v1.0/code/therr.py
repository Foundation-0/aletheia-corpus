from fit import *
P=predict(9.7892)
for m in(.002,.003,.005,.01): D.TH['mass']=m; print('error of the steps for masses %.1f %%: chi2 %.1f'%(100*m,chi2(P)[0]))
D.TH['mass']=.005
for q in(.15,.25,.35): D.TH['inv']=q; print('error of 1/alpha_i %.2f: %.1f'%(q,chi2(P)[0]))
D.TH['inv']=.25
b={'b':(3**.5/8,1.5),'s':(1/16/2**.5,2.5),'d':(2/3,5),'tau':((3/32)**.5,1.5),'mu':(1/32**.5,2.5),'e':(.25,5)}; d=1/9.7892
for n,(c,p) in b.items(): print(n,'short form over matrices %.4f'%(c*d**p/P['m'][RN.NM.index(n)]))
V=P['V']; f=P['o']['fV']; bb=Kof(9.7892)[0,2]; print('Vcb short/matrix %.3f Vub %.3f gamma short %.1f'%(4*d*d*math.sqrt(1+36*d*d/bb**2)/(V[1]*f),4*d**3/(V[2]*f),math.degrees(math.atan((2/d+1)*bb/16*(1+14*d*d/bb**2)))),'s12 %.3f s13 %.3f'%(3*d/P['p'][0],(bb*d)**2/P['p'][1]))
