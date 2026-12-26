import cmath, math

def poly_roots(coeffs):
    # coeffs in descending order: [a_n, a_{n-1}, ..., a_0]
    # Use Durand-Kerner method
    n = len(coeffs) - 1
    if n == 0: return []
    # Normalize
    lead = coeffs[0]
    coeffs = [c/lead for c in coeffs]
    # Initial guesses: roots of unity scaled
    roots = [cmath.exp(2j*math.pi*k/n) * (0.4 + 0.9j)**k for k in range(n)]
    for _ in range(200):
        max_delta = 0
        new_roots = []
        for i, r in enumerate(roots):
            # Evaluate polynomial at r
            p = coeffs[0]
            for c in coeffs[1:]:
                p = p * r + c
            # Denominator: product of (r - r_j) for j != i
            denom = 1.0+0j
            for j, rj in enumerate(roots):
                if j != i:
                    denom *= (r - rj)
            if abs(denom) < 1e-30:
                denom = 1e-30
            delta = p / denom
            new_roots.append(r - delta)
            max_delta = max(max_delta, abs(delta))
        roots = new_roots
        if max_delta < 1e-14:
            break
    return roots

def check_t(t, tol=1e-8):
    # P_t(X) = -X^25 + t*X^24 - t*X + 1
    # Descending: [-1, 0,...,0, t, 0,...,0, -t, 1]
    # Index:  0   1        24  25       1   0  (wait, let me be careful)
    # P_t(X) = 1 - t*X + t*X^24 - X^25
    # = -X^25 + t*X^24 + 0*X^23 + ... + 0*X^2 - t*X + 1
    coeffs = [0.0]*26
    coeffs[0] = -1.0   # X^25
    coeffs[1] = t      # X^24
    # coeffs[2..23] = 0  (X^23 down to X^2)
    coeffs[24] = -t    # X^1
    coeffs[25] = 1.0   # X^0
    roots = poly_roots(coeffs)
    moduli = [abs(r) for r in roots]
    all_on = all(abs(m - 1.0) < tol for m in moduli)
    max_dev = max(abs(m - 1.0) for m in moduli)
    return all_on, max_dev, moduli

# Scan
print("Scanning t in [-2, 2], step 0.01...")
on_circle = []
for i in range(401):
    t = -2.0 + i*0.01
    all_on, max_dev, _ = check_t(t, tol=1e-6)
    if all_on:
        on_circle.append(t)

if on_circle:
    print(f"  All 25 roots on |X|=1 for t in [{min(on_circle):.4f}, {max(on_circle):.4f}]")
    print(f"  Count: {len(on_circle)}/401")
else:
    print("  NONE found")

# Fine scan near boundaries
print("\nFine scan t in [-1.2, 1.2], step 0.001:")
fine = []
for i in range(2401):
    t = -1.2 + i*0.001
    all_on, max_dev, _ = check_t(t, tol=1e-6)
    if all_on:
        fine.append(t)
if fine:
    print(f"  Range: [{min(fine):.6f}, {max(fine):.6f}]")

# Exact checks
print("\nKey values:")
for t in [-1.0, -0.5, 0.0, 0.5, 1.0, 1.001, -1.001, 2.0, -2.0]:
    all_on, max_dev, _ = check_t(t, tol=1e-10)
    print(f"  t={t:+.3f}: all_on={all_on}, max_dev={max_dev:.2e}")

# Verify factorization: P_t(X) = (1-X^25) - t*X*(1-X^23)
print("\nFactorization: P_t(X) = (1-X^25) - tX(1-X^23)")
for t in [0.3, -0.7]:
    for X in [0.5+0.3j, 2.0, -1.0]:
        direct = 1 - t*X + t*X**24 - X**25
        factored = (1 - X**25) - t*X*(1 - X**23)
        match = abs(direct - factored) < 1e-10
        print(f"  t={t}, X={X}: match={match}")
