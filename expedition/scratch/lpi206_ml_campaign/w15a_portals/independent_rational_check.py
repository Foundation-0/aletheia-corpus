from fractions import Fraction as F
rows = [(217976794617, 137528045312), (1411629234715, 890638885193), (2605281674813, 1643749725074)]
P, H = 1193652440098, 753110839881

def interval(x):
    s = sum((2*x**(2*i+1)/(2*i+1) for i in range(100)), F(0))
    return s, s + 2*x**201/(201*(1-x*x))

def require(ok, description):
    if not ok:
        raise SystemExit('FAIL ' + description)
    print('PASS', description)

lo2, hi2 = interval(F(1,3))
lo3, hi3 = interval(F(1,2))
for q, h in rows:
    require(q*H-h*P == 1, f'{q}/{h} determinant')
    require(0 < q*lo2-h*hi3 and (q*hi2-h*lo3)/h < F('6.54e-24'), f'{q}/{h} rigorous log bracket')
    require(F(h,q) < lo2/hi3, f'{q}/{h} slope lower')
require(F('-1.59e-25') < (P*lo2-H*hi3)/H and (P*hi2-H*lo3)/H < F('-1.57e-25'), 'upper rational approximation')
require(all((rows[i][0]+P, rows[i][1]+H) == rows[i+1] for i in (0,1)), 'integer ladder')
require(sum(rows[-1]) == 4249031399887, 'ordinary step conversion')
