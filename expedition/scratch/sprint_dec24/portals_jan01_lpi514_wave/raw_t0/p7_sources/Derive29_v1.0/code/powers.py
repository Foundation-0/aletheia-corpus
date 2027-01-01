from running import *
r=9.78638; L=11.277; y,C=withcov(L); e=np.sqrt(np.diag(C))
T=dict(t=(8,0),b=(1.5,3),tau=(3,3),c=(8,5),s=(1/16,5),mu=(1,5),u=(8/3,10),d=(128/9,10),e=(2,10))
d=[]
for k,a,s in zip(NM,y,e): c,p=T[k]; z=math.sqrt(c/32)*r**(-p/2); d.append(math.log(z/a)); print('%-4s measured %.4e +-%.1f%%  power law %.4e  ratio %.4f  pull %+.1f   32 m^2 r^p/v^2 = %.4f'%(k,a,100*s,z,z/a,math.log(z/a)/s,32*a*a*r**p))
d=np.array(d); print('chi2 of 9 with correlations: %.1f'%(d@np.linalg.solve(C,d)))
