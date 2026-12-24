from math import isqrt
import time
C, d = 17, 2   # G = E_2 (g=2), a=1, b=2: need 2^C > 2^(8d)=2^16 -> C=17 minimal
assert_ok = (2 ** C > 2 ** (8 * d)) and not (2 ** (C - 1) > 2 ** (8 * d))
print("C=17 minimal:", assert_ok)
def cheap(s):
    w = s * s // (4 * C); m = w // (4 * d)
    if m < 1 or 4 * m > w or w < s + 5: return False, None
    u = s + (16 * w).bit_length()
    return m * C - w >= C * isqrt(u ** 3), (w, m, u)
t0 = time.time(); s_star = None
for s in range(1, 3_000_000):
    ok, info = cheap(s)
    if ok: s_star = s; break
print("first s passing final+basic conditions:", s_star, info, f"{time.time()-t0:.1f}s")
s = s_star; w, m, u = info
L = 1 << s; k = C * L
n = m + s + w * (k - L) + 5
u_chk = (n + 1).bit_length()
h = n // (u_chk * u_chk)
v = s + w * (k - L) + 5
T = 4 * (L + 1) * L * v + 1; D = L * L * k * T
c2LD = ((2 * L * D) ** 4).bit_length() <= w
print("u analytic == exact:", u == u_chk, "| 1<=h<=L:", 1 <= h <= L, "| 2LD<q^(1/4):", c2LD)
print("log2 N ~ n bits:", n.bit_length(), "-> N ~ 2^(2^%d)" % (n.bit_length() - 1), "| h(N) bits:", h.bit_length(), "| w =", w)
ok_prev, _ = cheap(s - 1); print("s*-1 passes?", ok_prev)
