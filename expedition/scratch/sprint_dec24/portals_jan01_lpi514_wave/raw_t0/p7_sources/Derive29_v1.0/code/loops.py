"""Could loops make a squared length count states?  (Sec. 8)
One Weyl field of charge T(R) adds (2/3) T(R) L/(2 pi) to 1/alpha, L = logarithm between the two ends. Three families: b = 4. They have N = 96 states, so one state adds L/(48 pi) to 1/alpha, that is L/(12 pi) to 4/alpha = 1/delta^2 + 1 + delta^2.
One state counts one if L = 12 pi: from the reduced Planck mass down to M_Pl exp(-12 pi). N drops out."""
import math
from model import MPL
PI=math.pi
if __name__=='__main__':
    print('M_Pl exp(-12 pi) = %.1f GeV'%(MPL*math.exp(-12*PI))); 
    for n,m in(('m_W',80.37),('m_H/sqrt2',88.53),('m_Z',91.19),('m_H',125.2),('m_t',172.6),('v',174.1)): L=math.log(MPL/m); print('   down to %-9s L/(12 pi) = %.4f ; 96 states add %.2f to 4/alpha, %.2f to 1/alpha'%(n,L/12/PI,96*L/12/PI,24*L/12/PI))
    for n,a,e in(('three forces',24.16,.12),('delta of the 22 numbers',(9.794**2+1+9.794**-2)/4,9.794*.008/2)): m=MPL*math.exp(-PI/2*a); print('1/alpha_U = %.2f(%.0f) from %s: the lower end is %.0f(%.0f) GeV'%(a,100*e,n,m,m*PI/2*e))
    print('the same formula as the quarter of a winding of the main paper, M_Pl exp(-pi/(2 alpha_U)): pi/2 = 2 pi/b with b = 4')
    print('obstacle: 24.2 is the strength at M = 9.2e15 GeV ; from the Planck mass down to M three families add only %.1f'%(2/PI*math.log(MPL/9.15e15)))
