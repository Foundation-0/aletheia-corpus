# exact arm vectors and rational Collatz-Wielandt bounds for H_r
import sys; sys.path.insert(0,'../explore')
from fam import Kvec
from fractions import Fraction as F
from math import isqrt
aD=(64*2926//8,64*1458//8); aI=(5123*8,2187*8)
vD=Kvec((2926*8,1458*8)); vI=Kvec((5123*8,2187*8)); print('arm D',vD,'arm I',vI)
for nm,(o,i) in (('D',vD),('I',vI)):
    C=o+i; tr=C*(3*C+2*o); print(nm,'C',C,'T',[[2*C*C+2*o*C,C*C+2*o*C],[C*C,C*C]],'disc',tr*tr-4*C**4)
