import json
from fractions import Fraction

def detM_exact(k):
    M=[[Fraction(2,k*(k+3)),Fraction(k*k+2*k-1,k*(k+3)),Fraction(-(k+1),k*(k+3))],
       [Fraction(-(k+1),k*(k+3)),Fraction(2,k*(k+3)),Fraction(k*k+2*k-1,k*(k+3))],
       [Fraction(k*k+2*k-1,k*(k+3)),Fraction(-(k+1),k*(k+3)),Fraction(2,k*(k+3))]]
    return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])
           -M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
           +M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))

def trM_exact(k):
    return Fraction(6,k*(k+3))

def peval(A,n): return sum(x*n**i for i,x in enumerate(A))

tn,td=[6],[0,3,1]
dn,dd=[1,0,0,1],[0,0,3,1]
ok=True
for k in range(50,501):
    t=trM_exact(k); d=detM_exact(k)
    if t!=Fraction(peval(tn,k),peval(td,k)) or d!=Fraction(peval(dn,k),peval(dd,k)):
        ok=False; print('FAIL',k,t,d); break
print('all 50..500 exact match:',ok)

ans={"probe":"P3_STRUCTURAL_INVARIANT_LEAP",
     "trace_num_coeffs":tn,"trace_den_coeffs":td,
     "det_num_coeffs":dn,"det_den_coeffs":dd}
with open('ANSWER_P3.json','w') as f: json.dump(ans,f,indent=2)
print(json.dumps(ans,indent=2))
