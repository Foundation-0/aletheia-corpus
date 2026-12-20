import sys, time, json
sys.path.insert(0,".")
import mu_lib as M
from math import gcd

def icbrt_floor(x):
    lo, hi = 0, 1
    while hi**3 <= x: hi *= 2
    while lo + 1 < hi:
        mid = (lo+hi)//2
        if mid**3 <= x: lo = mid
        else: hi = mid
    return lo

def exact_mu(n):
    start = min(n//2, icbrt_floor(n*n))
    return M.exact_mu_r2(n, start)

print("=== V2-3 CRT product bound test ===", flush=True)
known_mu_n = {2:3,3:8,4:14,5:23,6:32,7:47,8:61,9:78,10:97,11:117,12:139,13:166,14:189,15:219}
rows=[]
for m in range(2, 31):
    d1 = m+1; d2 = m*m - m + 1; n = m**3+1
    g = gcd(d1,d2)
    t0=time.time()
    mu1,_ = exact_mu(d1)
    mu2,_ = exact_mu(d2)
    rhs = mu1*d2 + mu2*d1 - mu1*mu2
    row = dict(m=m,n=n,d1=d1,d2=d2,gcd=g,mu1=mu1,mu2=mu2,rhs=rhs,m2=m*m)
    if m in known_mu_n:
        row['mu_n']=known_mu_n[m]
        row['rhs_ge_mu_n']= (rhs >= known_mu_n[m])
        row['mu_n_lt_m2']= (known_mu_n[m] < m*m)
    row['rhs_lt_m2']= (rhs < m*m)
    rows.append(row)
    print(f"m={m} n={n} d1={d1} d2={d2} gcd={g} mu1={mu1} mu2={mu2} rhs={rhs} m^2={m*m} rhs<m^2={rhs<m*m} rhs>=mu_n={row.get('rhs_ge_mu_n')} time={round(time.time()-t0,2)}", flush=True)
print("JSON=", json.dumps(rows), flush=True)
coprime_rows=[r for r in rows if r['gcd']==1]
print("coprime cases:", len(coprime_rows), "of", len(rows))
print("rhs_ge_mu_n violations among m<=15:", [(r['m'],r['rhs'],r['mu_n']) for r in coprime_rows if 'rhs_ge_mu_n' in r and not r['rhs_ge_mu_n']])
print("rhs_lt_m2 coprime count:", sum(1 for r in coprime_rows if r['rhs_lt_m2']), "/", len(coprime_rows))
