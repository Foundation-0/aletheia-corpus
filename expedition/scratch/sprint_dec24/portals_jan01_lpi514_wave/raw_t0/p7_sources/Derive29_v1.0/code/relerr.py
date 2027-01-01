from reltab import *
print('----'); I_=I
for nm,e,sh in (('b^3/(mu^2 v)',dict(b=3,mu=-2),1.),('tau^3/(mu^2 v)',dict(tau=3,mu=-2),8**.5),('e/(mu^5 /v^2)^(1/3)',dict(e=1,mu=-5/3),2/3),('mu',dict(mu=1),1),('b',dict(b=1),1),('tau',dict(tau=1),1)): a,s,c=rat(e); print(nm,'%.5g +- %.2f%% short %.5g ratio %.4f'%(a,100*s,sh,a/sh))
for n,p,co in(('mu',3,1),('b',2,1),('tau',2,2**.5),('c',3,8**.5),('s',3,.25),('u',5,(2/3)**.5),('d',5,3**.5),('e',5,2/3)): a,s,c=rat({n:1}); print('base from %s: %.3f +- %.3f'%(n,(co/a)**(1/p),(co/a)**(1/p)*s/p))
r0_=11.94
for n,p,co in(('t',0,.5),('b',2,1),('tau',2,2**.5),('mu',3,1),('c',3,8**.5),('s',3,.25),('u',5,(2/3)**.5),('d',5,3**.5),('e',5,2/3)): a,s,c=rat({n:1}); print('  %s pattern/measured at 11.94: %+.2f %% (error %.2f)'%(n,100*(co*r0_**-p/a-1),100*s))
