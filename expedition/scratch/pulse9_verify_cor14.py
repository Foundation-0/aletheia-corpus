#!/usr/bin/env python3
import math

def sigma_pow2(r, ell):
    # Exact sigma_r(2^ell) = (2^{r*(ell+1)} - 1) // (2^r - 1)
    num = (1 << (r * (ell + 1))) - 1
    den = (1 << r) - 1
    assert num % den == 0
    return num // den

def b_k_pow2(k, ell):
    m = 1 << ell
    if k == 6:
        num = (m * m - m + 1) * sigma_pow2(1, ell) - sigma_pow2(3, ell)
        assert num % 6 == 0
        return num // 6
    else:
        num = -(m * m) * sigma_pow2(k - 7, ell) + (m * m + 1) * sigma_pow2(k - 5, ell) - sigma_pow2(k - 3, ell)
        assert num % 24 == 0
        return num // 24

def ord_p_2(p):
    d, v = 1, 2 % p
    while v != 1:
        v = (v * 2) % p
        d += 1
    return d

print("=== EXACT-INT AUDIT OF 2608.18892 COR 1.4 vs THM 5.3 (n=0) ===")
for p in [3, 5, 7, 11, 13, 31, 127]:
    d = ord_p_2(p)
    is_mersenne = ((1 << d) - 1 == p)
    # Test Theorem 5.3 at n=0: m = 2^{dp-1}
    thm53_mods = [b_k_pow2(k, d * p - 1) % p for k in [6, 8, 10, 12]]
    line = f"p={p:3d} (d={d:2d}, Mersenne={str(is_mersenne):5s}): Thm5.3(2^(dp-1)) mod p = {thm53_mods}"
    if is_mersenne:
        # Test printed Corollary 1.4 at n=0: m = (p+1)^(p-1) = 2^{d(p-1)}
        cor14_mods = [b_k_pow2(k, d * (p - 1)) % p for k in [6, 8, 10, 12]]
        line += f" | PRINTED Cor1.4((p+1)^(p-1)) mod p = {cor14_mods}"
    print(line)

# Also check Theorem 5.3 for p=7 with n=0..5 (m = 2^{21} n + 2^{20} = 2^{20} (2n+1))
def sigma_general(r, n):
    # factor small n
    res = 1
    x = n
    f = 2
    while f * f <= x:
        if x % f == 0:
            e = 0
            while x % f == 0:
                x //= f
                e += 1
            res *= (pow(f, r * (e + 1)) - 1) // (pow(f, r) - 1)
        f += 1 if f == 2 else 2
    if x > 1:
        res *= (pow(x, r * 2) - 1) // (pow(x, r) - 1)
    return res

def b_k_general(k, n):
    if k == 6:
        num = (n * n - n + 1) * sigma_general(1, n) - sigma_general(3, n)
        assert num % 6 == 0
        return num // 6
    num = -(n * n) * sigma_general(k - 7, n) + (n * n + 1) * sigma_general(k - 5, n) - sigma_general(k - 3, n)
    assert num % 24 == 0
    return num // 24

p7_thm53_ok = all(b_k_general(k, (1 << 21) * n + (1 << 20)) % 7 == 0 for k in [6, 8, 10, 12] for n in range(10))
p3_thm53_fails = [(k, n, b_k_general(k, (1 << 6) * n + (1 << 5)) % 3) for k in [6, 8] for n in range(6) if b_k_general(k, (1 << 6) * n + (1 << 5)) % 3 != 0]
print("p=7 Thm 5.3 (n=0..9, k=6..12):", "ALL ZERO MOD 7" if p7_thm53_ok else "FAIL")
print("p=3 Thm 5.3 (n=0..5, k=6,8) non-zero mod 3:", p3_thm53_fails[:6])
