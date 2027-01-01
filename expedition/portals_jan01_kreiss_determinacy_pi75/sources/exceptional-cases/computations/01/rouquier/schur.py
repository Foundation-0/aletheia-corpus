"""Check the primitive lengths in the six Schur products of G19.

Chlouveraki, arXiv:0807.1476, Appendix 6.3, pp. 161--162 (PDF).
Rows below group factors up to coordinate permutations, inversion and
multiplication by roots of unity, which all preserve the norm used in Section 4.1.
"""
from collections import Counter
from math import gcd

# In each row r^d is the indicated monomial, where d is the row number.
# Products inside the strings are written by concatenation.
rad = ('', '', 'x0x1y0y1z0z1', 'x0x0x1y0y1y2z0z1z2',
       'x0x0x1x1y0y0y1y2z0z1z2z3', 'x0x0x0x1x1y0y0y1y1y2z0z1z2z3z4',
       'x0x0x0x1x1x1y0y0y1y1y2y2z0z0z1z2z3z4')
# tuples: multiplicity, power of r, numerator, denominator.
products = [
 [(7,0,'x0','x1'),(8,0,'x0y0z0','x1y1z1'),
  (6,0,'x0y0y0z0z0','x1y1y2z1z2'),(4,0,'x0x0y0y0z0z0z0','x1x1y1y2z1z2z3'),
  (2,0,'x0x0y0y0y0z0z0z0z0','x1x1y1y1y2z1z2z3z4'),
  (1,0,'x0x0x0y0y0y0y0z0z0z0z0','x1x1x1y1y1y2y2z1z2z3z4')],
 [(8,0,'y0','y2'),(6,0,'y0z0z1','y2z2z3'),(2,0,'y0y1z0z1z1','y2y2z2z3z4'),
  (4,1,'','x0y0z0'),(6,1,'','x1y2z2'),(2,1,'z0z1','x0y2z2z3z4')],
 [(7,0,'x0','x1'),(3,0,'x0z0z1','x1z3z4'),(6,1,'','x1y0z3'),
  (9,-1,'x0y0z0',''),(3,2,'','x0x1y0y1z3z4')],
 [(6,0,'y1','y0'),(8,-1,'x0y0z0',''),(4,1,'','x0y1z4'),
  (6,2,'','x0x1y0y1z0z1'),(4,2,'','x0x1y1y2z0z4')],
 [(3,0,'x0','x1'),(10,-1,'x0y0z0',''),(5,1,'','x1y2z0'),(10,-2,'x0x1y0y1z0z1','')],
 [(4,0,'z0','z1'),(6,1,'','x0y0z0'),(12,-2,'x0x1y0y1z0z1',''),
  (6,-3,'x0x0x1y0y1y2z0z1z2','')]
]

def lengths():
    for d,row in enumerate(products,1):
        count=Counter()
        for mult,power,num,den in row:
            h=[power*rad[d].count(v)+d*(num.count(v)-den.count(v))
               for v in 'x0 x1 y0 y1 y2 z0 z1 z2 z3 z4'.split()]
            assert sum(h[:2])==sum(h[2:5])==sum(h[5:])==0
            g=gcd(*h)
            h=[x//g for x in h]
            N=sum(x*x for x in h)//2
            assert N in (1,3,7,13,19,21,31)
            assert N!=13 or abs(h[0])==2
            count[N]+=mult
        assert sum(count.values())==28
        yield [count[k] for k in (1,3,7,13,19,21,31)]

if __name__=='__main__':
    print('degree N=1 3 7 13 19 21 31')
    for d,line in enumerate(lengths(),1):
        print(d,*line)
