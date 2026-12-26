def verify_ladders():
    """SU(2), TeX 1935–1965. Rational intervals for infinite one-face inertia and terminal gluing."""
    from math import isqrt

    def atan_bounds(b):
        lo = sum(Q((-1)**i, (2*i+1)*b**(2*i+1)) for i in range(18))
        return lo, lo + Q(1, 37*b**37)

    f, F = atan_bounds(5)
    g, G = atan_bounds(239)
    p = Q(3141592653589793238462, 10**21)
    P = p + Q(1, 10**21)
    check(p < 16*f-4*G < 16*F-4*g < P, "Machin alternating-series enclosure")
    kl, kh, tl, th = 8*p/13, 8*P/13, 13/(4*P), 13/(4*p)
    check(0 < tl < th < kl < kh, "one-face 0 < t < kappa")
    check(0 < Q(1, 3*kh) - 1/(5*kl-2*th), "one-face Schur margin per u^2")
    # At zero strength the matrix is diagonal and the proposed strict lower bound is exact.
    diagonal = [kl*n*(n+2) for n in range(3)]
    check(diagonal[0] < diagonal[1] < diagonal[2] and diagonal[1]-diagonal[0] == 3*kl,
          "one-face strict inequality fails at u=0")

    def inertia(e):
        # Shift off 2t I. Schur elimination of n>=8 costs at most this positive correction.
        a, b = 0, th**2/(80*kl-2*th-e)
        if b <= 0:
            raise ValueError("nonpositive tail denominator")
        neg = 0
        for n in range(7, -1, -1):
            lo, hi = n*(n+2)*kl-e-b, n*(n+2)*kh-e-a
            if lo > hi or lo*hi <= 0:
                raise ValueError("ambiguous Jacobi pivot")
            neg += int(hi < 0)
            q = [v*v/d for d in (lo, hi) for v in (tl, th)]
            a, b = min(q), max(q)
        return neg

    trials = [Q(k, 10**13) for k in (-1810127050945, -1810127050944,
                                      58701126557527, 58701126557528)]
    check([inertia(e) for e in trials] == [0, 1, 1, 2], "one-face infinite Jacobi inertia")
    a0, b0, a1, b1 = trials
    first = Q("6.05112536084")
    check(first < a1-b0 < b1-a0 < Q("6.05112536085"), "one-face certified gap enclosure")

    # Rounding down at each recurrence. Isqrt supplies the lower square root
    # and its successor supplies the upper, in units of 10^(-24).
    scale = 10**24

    def down(z):
        return Q((z*scale)//1, scale)

    def root(z):
        return Q(isqrt((z*scale**2)//1), scale)

    def lower(a, b, v):
        return down((a+b-root((a-b)**2+4*v*v)-Q(1, scale))/2)

    N = 1024
    ps = [2] + [j for j in range(3, 8200, 2)
                if all(j % q for q in range(3, isqrt(j)+1, 2))]
    check(ps[N-1] == 8161, "ladder tail start")
    for harmonic, uniform, target in ((False, False, "4.08680968255"),
                                      (False, True, "4.05825"),
                                      (True, False, "3.52294"),
                                      (True, True, "3.45054")):
        L = 3*kl if uniform else first
        bound = Q(target)
        prefix = L
        for j in range(2, N+1):
            w = Q(1, j) if harmonic else Q(13, ps[j-1]**2 + ps[j]**2)
            upper = w*th
            d = lower(9*kl/4, 6*kl-2*upper, upper)
            gain = 0 if uniform else (root(9*kh**2+4*(w*tl)**2)-3*kh)/2
            L = down(lower(L, d, upper)+gain)
            prefix = min(prefix, L)
        tail = th**2/N if harmonic else (13*th/2)**2/(6*ps[N-1]**3)
        check(prefix > bound and d > L and L-tail/(d-L) > bound,
              ("harmonic" if harmonic else "Matthews") +
              (" uniform" if uniform else " full") + " fixed-spacing gap > " + target)
