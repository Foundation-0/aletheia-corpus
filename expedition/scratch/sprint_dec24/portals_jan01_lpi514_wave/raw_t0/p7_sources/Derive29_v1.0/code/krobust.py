"""Do the five simple numbers survive other choices?  Other global fits for theta23, other errors of the steps, delta read from the masses instead of the dark energy."""
from fast import *
import fast
N=('W','H','c1','c3','s2')
def run(nm,r=9.7892):
    x0=simple5(r); f=lambda q:chi2K(r,K5(q)); x,f0=best(f,x0.copy(),6); s=np.sqrt(np.diag(curve(f,x))); d=(x-x0)/s; print('%-46s'%nm,' '.join('%s %.4f(%.4f)'%z for z in zip(N,x,s)),'| off %s | chi2 %.1f, simple %.1f'%(' '.join('%+.1f'%q for q in d),f0,f(x0)),flush=True)
run('as in the article'); P0=fast.s23pull
fast.s23pull=lambda x:(x-.546)/.021; run('theta23 = 0.546(21)')
fast.s23pull=lambda x:float(np.interp(x,[.44,.4439,.4557,.4703,.4908,.5383,.5594,.5735,.60],[-3.5,-3,-2,-1,0,1,2,3,5])); run('theta23 of the second group (0.491)')
fast.s23pull=lambda x:0.; run('theta23 left out'); fast.s23pull=P0
D.TH['mass']=.003; run('steps 0.3 % for masses'); D.TH['mass']=.01; run('steps 1 %'); D.TH['mass']=.005
run('1/delta = 9.7947',9.7947); run('1/delta = 9.80',9.80); run('1/delta = 9.7864',9.7864)
