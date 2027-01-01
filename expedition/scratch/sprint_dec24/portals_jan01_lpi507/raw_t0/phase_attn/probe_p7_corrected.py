#!/usr/bin/env python3
"""P7 corrected: MMSE attenuation law via orthogonality principle.
Claim (README v6): 'Any optimal MMSE quantizer attenuates dot products by
E[q^T k_hat] = (1 - NMSE_K)(q^T k)'.

Exact content: for the MMSE-optimal quantizer, error eps = k - k_hat is orthogonal
to k_hat (E[k_hat . eps] = 0). Hence the linear regression coefficient of k_hat on k is
  alpha = E[k.k_hat]/E[k.k] = E[||k_hat||^2]/(E[||k_hat||^2]+E[||eps||^2]) = 1 - NMSE,
and k_hat = alpha*k + eps' with eps' orthogonal to k in L2. So for ANY fixed query q,
the signal component of q.k_hat is attenuated by exactly alpha = 1-NMSE:
  q.k_hat = (1-NMSE)(q.k) + q.eps',  E[(q.eps')^2] = ||q||^2 * NMSE * E[k^2]/d.
Tests:
  A) slope of regression k_hat ~ k equals 1-NMSE (Monte-Carlo, 4-level Lloyd-Max)
  B) E[k.k_hat] == (1-NMSE) E[k.k]  (q = k case, exact identity)
  C) per-sample: q.k_hat ≈ (1-NMSE)(q.k) with residual variance ||q||^2*NMSE/d (q fixed)
"""
import math, random

random.seed(7)

def lloyd_max_4(iters=300):
    cent = [-2.0, -0.5, 0.5, 2.0]
    for _ in range(iters):
        bounds = [(cent[i]+cent[i+1])/2 for i in range(3)]
        newc = []
        edges = [-math.inf]+bounds+[math.inf]
        for i in range(4):
            lo, hi = edges[i], edges[i+1]
            a = lo if math.isfinite(lo) else hi-40
            b = hi if math.isfinite(hi) else lo+40
            N = 40000
            xs = [a+(b-a)*k/N for k in range(N+1)]
            num = sum(x*math.exp(-x*x/2) for x in xs)
            den = sum(math.exp(-x*x/2) for x in xs)
            newc.append(num/den)
        cent = newc
    bounds = [(cent[i]+cent[i+1])/2 for i in range(3)]
    return bounds, cent

bounds, cent = lloyd_max_4()
print("Lloyd-Max 4-level boundaries:", [round(b, 4) for b in bounds])
print("Lloyd-Max 4-level centroids :", [round(c, 4) for c in cent])

def q4(x):
    for i, b in enumerate(bounds):
        if x < b: return cent[i]
    return cent[-1]

N = 200000
xs = [random.gauss(0, 1) for _ in range(N)]
khs = [q4(x) for x in xs]

Ekk = sum(x*x for x in xs)/N
Ekhkh = sum(x*kh for x, kh in zip(xs, khs))/N
Ekh2 = sum(kh*kh for kh in khs)/N
Eeps2 = sum((x-kh)**2 for x, kh in zip(xs, khs))/N
NMSE = Eeps2/Ekk
alpha_reg = Ekhkh/Ekk                      # regression slope of k_hat on k
print(f"\nE[k^2]={Ekk:.5f}  E[k.k_hat]={Ekhkh:.5f}  E[k_hat^2]={Ekh2:.5f}  E[eps^2]={Eeps2:.5f}")
print(f"NMSE={NMSE:.5f}  1-NMSE={1-NMSE:.5f}  regression slope alpha={alpha_reg:.5f}")

okA = abs(alpha_reg-(1-NMSE)) < 0.01
print(f"[{'PASS' if okA else 'FAIL'}] P7A regression slope == 1-NMSE  (|d|={abs(alpha_reg-(1-NMSE)):.5f})")

okB = abs(Ekhkh-(1-NMSE)*Ekk) < 0.01 and abs(Ekh2-(1-NMSE)*Ekk) < 0.01
print(f"[{'PASS' if okB else 'FAIL'}] P7B E[k.k_hat]==E[k_hat^2]==(1-NMSE)E[k^2] (orthogonality+Pythagoras)")

# orthogonality principle E[k_hat . eps] = 0
Ekh_eps = sum(kh*(x-kh) for x, kh in zip(xs, khs))/N
okB2 = abs(Ekh_eps) < 0.01
print(f"[{'PASS' if okB2 else 'FAIL'}] P7B2 orthogonality E[k_hat.eps]={Ekh_eps:.6f} ~ 0")

# C) fixed query q, per-sample attenuation with predicted residual variance
random.seed(99)
d = 8
q = [random.gauss(0, 1) for _ in range(d)]
M = 60000
rats = []
resid = []
for _ in range(M):
    k = [random.gauss(0, 1) for _ in range(d)]
    kh = [q4(v) for v in k]
    l0 = sum(a*b for a, b in zip(q, k))
    l1 = sum(a*b for a, b in zip(q, kh))
    if abs(l0) > 1e-6:
        rats.append(l1/l0)
    resid.append(l1-(1-NMSE)*l0)
mean_ratio = sum(rats)/len(rats)
var_resid = sum(r*r for r in resid)/len(resid)
pred_var = sum(a*a for a in q)*NMSE*Ekk/d
print(f"\nfixed q: mean(q.k_hat/q.k)={mean_ratio:.4f} (predicted {1-NMSE:.4f})")
print(f"residual var={var_resid:.4f} predicted ||q||^2*NMSE*E[k^2]/d={pred_var:.4f}")
okC = abs(mean_ratio-(1-NMSE)) < 0.05 and abs(var_resid-pred_var) < 0.5*pred_var+0.05
print(f"[{'PASS' if okC else 'FAIL'}] P7C per-sample attenuation (1-NMSE) with predicted noise variance")
print(f"\n==== P7 corrected: {'ALL PASS' if (okA and okB and okB2 and okC) else 'SEE ABOVE'} ====")
print("Note: claimed factors 0.9677 (q3/8-level), 0.8860 (q2/4-level), 0.6804 (e8/1.125b)")
print("are model+layer-specific NMSE values; the LAW alpha=1-NMSE itself is exact.")
