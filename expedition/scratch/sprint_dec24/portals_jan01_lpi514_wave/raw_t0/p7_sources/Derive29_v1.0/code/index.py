"""How many quanta does a winding of the ten lines bind?  Index theorem in two dimensions: a field of charge q has |q| zero modes in one unit of flux.
Closed turns in Spin(10): integer vectors h with even sum (turns of the five planes, in half turns of a spinor) ; charge of a component of the spinor 16: q = (h . s)/2, s = +-1 with an even number of minus signs.
Counts for three families: Weyl fields that run one way (q > 0) and the other way (q < 0), all modes, and modes x 2 (particle and antiparticle)."""
import numpy as np, itertools as it
S=np.array([s for s in it.product((1,-1),repeat=5) if np.prod(s)==1])
def count(h): q=S@np.array(h)/2; assert np.allclose(q,np.round(q)); return 3*q[q>0].sum(),-3*q[q<0].sum()
if __name__=='__main__':
    print('h (turns)        one way / other way / all / all x 2'); T=[(1,1,0,0,0),(2,0,0,0,0),(1,1,1,1,0),(2,2,0,0,0),(2,1,1,0,0),(2,2,2,0,0),(0,0,0,2,2),(0,0,0,2,0),(1,1,1,1,2),(2,2,2,2,2),(2,2,2,2,0),(4,0,0,0,0)]
    for h in T: a,b=count(h); print('  %-16s %3.0f %3.0f %4.0f %5.0f'%(h,a,b,a+b,2*(a+b)))
    hit={}
    for h in it.product(range(0,4),repeat=5):
        if sum(h)%2==0 and sum(h) and tuple(sorted(h,reverse=True))==h: a,b=count(h); hit.setdefault(int(2*(a+b)),[]).append((sum(x*x for x in h),h))
    print('smallest turns with 96 states bound: ',sorted(hit.get(96,[]))[:4]); print('all counts up to length^2 8: ',sorted((n,k[0]) for k,n in((min(v),k) for k,v in hit.items()) if k[0]<=8))
    print('doublets of three families: %d left, %d right ; one SU(2) winding binds one per doublet'%(3*4,3*4))
