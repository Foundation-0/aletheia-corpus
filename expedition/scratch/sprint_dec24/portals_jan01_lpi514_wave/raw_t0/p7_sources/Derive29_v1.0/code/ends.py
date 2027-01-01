"""A reading for the two weights of K + 1/2 = W c c^T + H s s^T (Sec. 4).
1  a wave that falls off as exp(-x/delta) from an end at the distance L answers to a stretch with L/delta - 1/2 ; W = 1 + 1/delta: L = 1 + delta
2  H = 1/2: for the wave without turns the far end cancels the -1/2 of the norm ; without the core K_33 = 0, as for a wave that is constant along the line
3  one such bound wave cannot serve all three: the shares c^2 add up to more than 1
4  the same numbers from the data (five numbers free, kdata.json)"""
import json, math, numpy as np
from scipy.integrate import quad
from model import Kof
J=json.load(open('kdata.json'))['all']; x=np.array(J['x']); C=np.array(J['C']); r=9.7892; d=1/r
if __name__=='__main__':
    for L in(1.,1+d,2.):
        psi=lambda t:math.sqrt(2/d)*math.exp(-(L-t)/d); I=quad(lambda t:t*psi(t)*psi(t)/d,L-40*d,L,limit=400,points=[L-d,L-5*d])[0]; n=quad(lambda t:psi(t)**2,L-40*d,L,limit=400,points=[L-d,L-5*d])[0]; print('1 end at L = %.4f: norm %.6f, answer to a stretch %.5f, L/delta - 1/2 = %.5f'%(L,n,I,L/d-.5))
    print('   W delta from the data: %.3f(%.0f) ; 1 + delta = %.3f ; 1 is %.0f errors away'%(x[0]*d,1e3*d*math.sqrt(C[0,0]),1+d,(x[0]*d-1)/(d*math.sqrt(C[0,0]))))
    print('   (L - 1)/delta = %.2f(%.0f)'%((x[0]*d-1)/d,100*math.sqrt(C[0,0])))
    K=Kof(r); print('2 K_33 = %.4f = W c3^2 = 4 delta (1 + delta) = %.4f ; H - 1/2 from the data: %+.3f(%.0f)'%(K[2,2],4*d*(1+d),x[1]-.5,1e3*math.sqrt(C[1,1])))
    print('3 shares of the three waves at the near end: 4/9 + 1 + 4 delta^2 = %.3f'%(4/9+1+4*d*d))
    print('4 third own mass of the coloured lines: 1/delta + 1/2 = %.4f, the bound wave alone: L/delta - 1/2 = %.4f'%(r+.5,(1+d)/d-.5))
