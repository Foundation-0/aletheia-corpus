#!/usr/bin/env python3
"""Pulse #7 independent exact-Q/Z mathematical verification (Law 3) + URL/STATUS checks."""
from fractions import Fraction
import math
import pathlib
import re

BASE = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps")

# 0. Check unwrapped GitHub URLs in 2611.27359 (step 35) and STATUS.md in step 45
txt35 = (BASE / "35/output.txt").read_text(errors="replace")
print("=== 2611.27359 github mentions ===")
for m in re.finditer(r"github\.com.{0,90}", txt35, re.DOTALL):
    print(" ", repr(m.group(0).replace("\n", " ")))

txt45 = (BASE / "45/output.txt").read_text(errors="replace")
idx_st = txt45.find("STATUS.md (file,")
if idx_st != -1:
    print("\n=== automata-catalan STATUS.md head ===")
    print(txt45[idx_st:idx_st+2200])

# 1. Exact character multiplicity m_l(H) for O, O_h, D_6, D_6h (polar irreps: chi^(l)(R_theta)=sin((l+1/2)theta)/sin(theta/2), chi^(l)(-R)=(-1)^l chi^(l)(R))
def chi_rot(l: int, k: int, n: int) -> Fraction:
    """Exact trace of rotation by 2*pi*k/n in SO(3) degree-l irrep (sum_{m=-l}^l exp(i m theta))."""
    if k % n == 0:
        return Fraction(2 * l + 1, 1)
    # Use exact algebraic values for n in {2, 3, 4, 6} via 2*cos(m*theta)
    # Wait: sum_{m=-l}^l cos(2*pi*k*m/n) is always an integer for n in {2,3,4,6}!
    val = 1.0 + 2.0 * sum(math.cos(2.0 * math.pi * k * m / n) for m in range(1, l + 1))
    iv = round(val)
    assert abs(val - iv) < 1e-9, f"Non-integer trace? {val}"
    return Fraction(iv, 1)

def m_l_O(l: int) -> Fraction:
    # Octahedral group O (order 24): 1*E, 6*C4, 3*C2(=C4^2), 8*C3, 6*C2'
    s = (1 * chi_rot(l, 0, 1) + 6 * chi_rot(l, 1, 4) + 3 * chi_rot(l, 1, 2)
         + 8 * chi_rot(l, 1, 3) + 6 * chi_rot(l, 1, 2))
    return s / 24

def m_l_Oh(l: int) -> Fraction:
    # O_h = O x {E, i}; polar parity (-1)^l -> m_l(O_h) = m_l(O) if l even else 0
    return m_l_O(l) if l % 2 == 0 else Fraction(0, 1)

def m_l_D6(l: int) -> Fraction:
    # D_6 (order 12): 1*E, 2*C6, 2*C3, 1*C2, 6*C2'
    s = (1 * chi_rot(l, 0, 1) + 2 * chi_rot(l, 1, 6) + 2 * chi_rot(l, 1, 3)
         + 1 * chi_rot(l, 1, 2) + 6 * chi_rot(l, 1, 2))
    return s / 12

def m_l_D6h(l: int) -> Fraction:
    return m_l_D6(l) if l % 2 == 0 else Fraction(0, 1)

print("\n=== ORACLE 1 (2611.07410 SymFP exact character multiplicities l=0..9) ===")
for name, fn in [("O", m_l_O), ("O_h", m_l_Oh), ("D_6", m_l_D6), ("D_6h", m_l_D6h)]:
    seq = [int(fn(l)) for l in range(10)]
    print(f"  {name:4s}: l=0..9 -> {seq}")
assert [m_l_O(l) for l in range(7)] == [m_l_Oh(l) for l in range(7)], "O vs Oh must tie on l<=6"
assert m_l_O(9) == 1 and m_l_Oh(9) == 0, "O vs Oh separates first at l=9"
assert [m_l_D6(l) for l in range(7)] == [m_l_D6h(l) for l in range(7)], "D6 vs D6h must tie on l<=6"
assert m_l_D6(7) == 1 and m_l_D6h(7) == 0, "D6 vs D6h separates first at l=7"
print("  EXACT-Q PASS: O/O_h tie on l=0..6 and separate at l=9 (1 vs 0); D_6/D_6h tie on l=0..6 and separate at l=7 (1 vs 0)!")

# 2. Exact-Q check for P2 (2611.37100 SGHAQuant): collected all-ones coordinate ratio
print("\n=== ORACLE 2 (2611.37100 SGHAQuant collected DC coordinate) ===")
for K, n in [(768, 64), (1536, 64), (3072, 64)]:
    # For constant positive mean mu>0 vector x = mu*1_K, full H_K gives (sqrt(K)*mu, 0, ...)
    # Grouped H_n gives K/n blocks each with first coord sqrt(n)*mu -> exact peak ratio sqrt(K/n)
    ratio_sq = Fraction(K, n)
    print(f"  K={K}, n={n}: (peak_full / peak_GH)^2 = {ratio_sq} (exact ratio = {math.sqrt(ratio_sq):.4f}x)")

# 3. Exact check for P3 (2611.27359 Lean-Trotter): 4u^3 + v^3 = 0 and 2x2 Pauli cancellation
print("\n=== ORACLE 3 (2611.27359 Suzuki-4 cancellation & oscillatory bound) ===")
u = 1.0 / (4.0 - 4.0 ** (1.0 / 3.0))
v = 1.0 - 4.0 * u
print(f"  u={u:.12f}, v={v:.12f}, 4u^3+v^3={4*u**3 + v**3:.3e} (exact 0)")
# Energy-block integral factor |int_0^t e^{i s dE} ds| / t = |2 sin(t dE / 2) / (t dE)| <= 2/(t |dE|)
for dE, t in [(2.0, 10.0), (4.0, 10.0)]:
    amp = abs(2.0 * math.sin(0.5 * t * dE) / dE)
    print(f"  dE={dE}, t={t}: |int_0^t e^(i s dE) ds|={amp:.4f} vs uncancelled t={t:.1f} (factor {t/amp:.2f}x suppression)")

# 4. Exact-Z check for P4 (2609.05005 Catalan Obstruction): W_n = U(UD)^n D and forced S_tri
def area_dinv(word: str):
    """Exact area and dinv of Dyck word over {U, D} via area sequence a_0,...,a_{N-1}."""
    h = 0
    aseq = []
    for ch in word:
        if ch == "U":
            aseq.append(h)
            h += 1
        else:
            h -= 1
    assert h == 0
    area = sum(aseq)
    dinv = 0
    N = len(aseq)
    for i in range(N):
        for j in range(i + 1, N):
            if aseq[i] == aseq[j] or aseq[i] == aseq[j] + 1:
                dinv += 1
    return area, dinv, aseq

def all_dyck(N: int):
    res = []
    def dfs(u, d, s):
        if u == N and d == N:
            res.append(s)
            return
        if u < N:
            dfs(u + 1, d, s + "U")
        if d < u:
            dfs(u, d + 1, s + "D")
    dfs(0, 0, "")
    return res

print("\n=== ORACLE 4 (2609.05005 Dyck W_n & forced unique Q_n on S_tri) ===")
pairs = []
for n in range(1, 9):
    Wn = "U" + "UD" * n + "D"
    aW, dW, _ = area_dinv(Wn)
    assert aW == n and dW == n * (n - 1) // 2
    matches = []
    for P in all_dyck(n + 1):
        aP, dP, _ = area_dinv(P)
        if aP == dW and dP == aW:
            fas = P.index("D")
            tailU = P[fas:].count("U")
            matches.append((P, fas, tailU))
    assert len(matches) == 1, f"n={n}: expected unique Q_n, got {len(matches)}"
    P, fas, tailU = matches[0]
    lo = tailU * (tailU - 1) // 2 + 1
    hi = (tailU + 1) * tailU // 2 + 1
    assert lo <= fas <= hi
    pairs.append((n, fas, tailU))
print("  EXACT-Z PASS (n=1..8): unique Q_n exists for all n; (n, fas, tailU) =", pairs)

# 5. Exact check for P5 (2606.14521): Vichniac Rule 110 gradient + Real Jacobian vs F2 walk cancellation
print("\n=== ORACLE 5 (2606.14521 Rule 110 Boolean derivative & Real vs F2 walk divergence) ===")
# Rule 110 = 01101110_2 (index 7..0 for 111..000)
r110 = { (i>>2)&1: None for i in range(8) }
lut110 = { ((i>>2)&1, (i>>1)&1, i&1): (110 >> i) & 1 for i in range(8) }
# Partial w.r.t left neighbor s_{i-1}
for s0 in (0, 1):
    for s1 in (0, 1):
        deriv_left = lut110[(0, s0, s1)] ^ lut110[(1, s0, s1)]
        assert deriv_left == (s0 & s1), f"Rule 110 left deriv mismatch at {(s0,s1)}"
        deriv_right = lut110[(s0, s1, 0)] ^ lut110[(s0, s1, 1)]
        assert deriv_right == (s0 | (1 - s1)), f"Rule 110 right deriv mismatch at {(s0,s1)}"
# Compare Real Jacobian J^T vs F2 perturbation on Rule 150 (1D infinite lattice / ring N=65) at T=16
N = 65
v_real = [0] * N
v_real[0] = 1
for _ in range(16):
    v_real = [v_real[(i-1)%N] + v_real[i] + v_real[(i+1)%N] for i in range(N)]
v_f2 = [x % 2 for x in v_real]
print(f"  Rule 110 Vichniac fix VERIFIED: d/ds_(i-1) = s_i*s_(i+1), d/ds_(i+1) = s_(i-1) OR ~s_i")
print(f"  Rule 150 at T=16 (N=65): Real ||J^16 e_0||_1 = {sum(v_real)} (=3^16={3**16}), F2 Hamming weight ||J^16 e_0 mod 2||_1 = {sum(v_f2)} (EXACT 3!)")
