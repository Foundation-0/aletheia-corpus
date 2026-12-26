"""Exact checks of the finite claims made in the examples, remarks and tables added for readability.

Each part re-evaluates, in exact rational arithmetic, numbers stated in the text
(the paper location is given in each part header). Nothing here is used by a proof
that is not also proved in the text."""
from fractions import Fraction
from math import ceil, floor

if not __debug__:
    raise RuntimeError("Enable assertions (do not run with -O).")


# ----------------------------------------------------------------------
# Section 3 (Table 4 new columns; Figure 2 caption; Lemma 3.6 display), Section 4 (example after Proposition 4.1), Section 5 (Remarks on the deficit example and on the divisor bound at 1/m)
# ----------------------------------------------------------------------
def part_a():
    from fractions import Fraction as F
    from math import ceil, floor

    def bands(k, t):
        """lengths of the bands (j/(k+1), j/k) of U_k inside [0,t] (list of (j, length))"""
        out = []
        j = 1
        while F(j, k+1) < t:
            out.append((j, min(t, F(j, k)) - F(j, k+1)))
            j += 1
        return out

    def leb(k, t):
        return sum(l for _, l in bands(k, t))

    rows = [  # e, f, D, B, k, l
        (F(1,4), F(2,7), F(79,280), F(1,20), 4, 7),
        (F(2,7), F(3,10), F(921,3080), F(3,56), 7, 10),
        (F(3,10), F(1,3), F(67,220), F(3,55), 10, 3),
        (F(1,3), F(2,5), F(23,60), F(1,12), 3, 5),
        (F(2,5), F(3,7), F(59,140), F(1,10), 5, 7),
        (F(3,7), F(1,2), F(37,84), F(3,28), 7, 2),
    ]
    expected_q = [4, 4, 4, 3, 3, 3]
    expected_max = [F(1,20), F(1,20), F(3,55), F(1,12), F(37,420), F(3,28)]
    for i, (e, f, D, B, k, l) in enumerate(rows, 1):
        # k-side: full bands j=1..J of U_k, the last ending exactly at e = J/k
        bk = bands(k, e)
        J = len(bk)
        assert F(J, k) == e and all(L == F(j, k*(k+1)) for j, L in bk)
        assert sum(L for _, L in bk) == F(J*(J+1), 2*k*(k+1)) == B
        # l-side: full bands j < J' and the partial band J' (J'/(l+1) < D < J'/l), and f <= J'/l
        bl = bands(l, D)
        Jp = len(bl)
        assert F(Jp, l+1) < D < F(Jp, l) and f <= F(Jp, l) and F(Jp, l+1) < D
        assert all(L == F(j, l*(l+1)) for j, L in bl[:-1])
        full = F((Jp-1)*Jp, 2*l*(l+1))
        assert full + (D - F(Jp, l+1)) == B == leb(l, D)
        # (D,f) inside the band (Jp/(l+1), Jp/l)  -> Leb(U_l cap [0,d]) = B + d - D on [D,f]
        # band counts in parentheses: bands of U_k meeting (0,d) for d<D, of U_l for d>=D
        kb, lb = [(1, 2), (2, 3), (3, 1), (1, 2), (2, 3), (3, 1)][i-1]   # table column (bands)
        assert ceil((k+1)*D) - 1 == kb and ceil((l+1)*f) - 1 == lb
        q = ceil(1/D)
        assert q == expected_q[i-1]
        mx = max(F(1, q*(q+1)), D - F(1, q))
        assert mx == expected_max[i-1] and mx <= B
        eq_terms = [t for t in (F(1, q*(q+1)), D - F(1, q)) if t == B]
        print(f"tab:S-intervals row {i}: k-side ({'+'.join(str(j) for j in range(1,J+1))})/{k*(k+1)} = {B};"
              f" l-side ({'+'.join(str(j) for j in range(1,Jp))})/{l*(l+1)} + (D - {Jp}/{l+1}) = {B};"
              f" (D,f) in ({Jp}/{l+1},{Jp}/{l}); q={q}; max={mx}; equality terms={len(eq_terms)}")
    # seams (unchanged, confirmation): B + f - D is next row's B; at 1/2: 1/6
    for i in range(5):
        e, f, D, B, k, l = rows[i]
        assert B + f - D == rows[i+1][3]
    e, f, D, B, k, l = rows[5]
    assert B + f - D == F(1, 6)

    # Remark (sec/05): h_k(1/m) maximal exactly at k=m, m+1, value 1/(m(m+1)) = S(1/m)
    def h(k, d): return (2*k*d - 1) / F(k*(k+1))
    def sigma(d):
        # S via prop:S-formula rows and t_m intervals
        for (e, f, D, B, k, l) in rows:
            if e <= d <= f: return B + max(F(0), d - D)
        m = floor(1/d)
        if 1/F(m) != d and d < F(1,4):
            pass
        # d in [1/(m+1),1/m], m>=4
        for m in range(4, 10**4):
            if F(1, m+1) <= d <= F(1, m):
                Bm = F(1, (m+1)*(m+2)); tm = F(1, m+1) + Bm
                return Bm + max(F(0), d - tm)
    for m in range(2, 60):
        d = F(1, m)
        vals = {k: h(k, d) for k in range(1, 20*m)}
        top = max(vals.values())
        assert top == F(1, m*(m+1)) == sigma(d) == leb(m, d)
        assert sorted(k for k, v in vals.items() if v == top) == [m, m+1]
    print("rem (sec/05): h_*(1/m)=1/(m(m+1))=S(1/m), argmax {m,m+1}, checked 2<=m<60 (k<20m)")

    # lem:S-lower-bounds(a): at r=5,6 the two formulas agree
    def a_bound(N, r): return 2*max(1 - r/F(N+1), r/F((N+1)*(N+2)))
    assert a_bound(4, F(5)) == a_bound(5, F(5)) == F(1, 3)
    assert a_bound(5, F(6)) == a_bound(6, F(6)) == F(2, 7)
    assert all(a_bound(4, r) == max(2 - 2*r/5, r/15) for r in [F(4), F(9,2), F(5)])
    assert all(a_bound(5, r) == max(2 - r/3, r/21) for r in [F(5), F(11,2), F(6)])
    print("lem:S-lower-bounds(a): r=5 -> 1/3, r=6 -> 2/7 for both N")

    # lem:finite-selection: identities of item 21
    for N in range(1, 200):
        tN = F(N+3, (N+1)*(N+2)); BN = F(1, (N+1)*(N+2))
        assert F(1, 2*N) < tN < F(1, N)
        assert ((N+1)*(N+2) < 2*N*(N+3)) and (N*(N+3) < (N+1)*(N+2))
        lhs = (2*tN - F(1, 2*N)) / (2*N+1) <= BN
        assert lhs == (F(5, (N+1)*(N+2)) <= F(1, 2*N)) == (N*N - 7*N + 2 >= 0)
    print("lem:finite-selection: 5/((N+1)(N+2)) <= 1/(2N) iff N^2-7N+2>=0, N<200")

    # fig:S caption: S(1/4)=P_5(1/4)=1/20 < 1/16; Gamma = 1/4 + M
    def P(m, d): return sum(max(F(0), d - F(j, m-1)) for j in range(m)) / m
    assert sigma(F(1,4)) == P(5, F(1,4)) == F(1,20) < F(1,16) == F(1,4)/4
    assert F(1,4) + F(1,20) == F(3,10) and F(1,4) + F(1,16) == F(5,16)
    print("fig:S: S(1/4)=P_5(1/4)=1/20<1/16; 1/4+1/20=3/10, 1/4+1/16=5/16")

    # deficit example (sec/05): G={0}, M={0} u [alpha,inf), 0<alpha<d/2
    def Phi(x, u):
        s = F(0); j = 0
        while u - j*x > 0:
            s += u - j*x; j += 1
        return s
    for d in [F(1,2), F(1,3), F(2,7)]:
        for alpha in [d/7, d/3, d/2 - F(1,1000)]:
            x = d - alpha               # mu(M[d])
            assert Phi(x, d - x) == alpha
            # deficit t - Leb(M cap [0,t]) = min(t, alpha), sup = alpha
            for t in [alpha/2, alpha, 2*alpha, F(5)]:
                assert t - max(F(0), t - alpha) == min(t, alpha)
    print("deficit example: Phi_{d-alpha}(alpha)=alpha, deficit = min(t,alpha)")

    # prop:dedup-refl example n=10, m=7
    n, m = 10, 7
    pairs = [(y, n - y) for y in range(n - m, n) if 2*y < n]
    assert pairs == [(3, 7), (4, 6)] and len(pairs) == m - n//2 == (n + 1)//2 - (n - m)
    assert set(range(n - m, m + 1)) == {3, 7, 4, 6, 5}
    print("prop:dedup-refl example: [3,7] = {3,7} u {4,6} u {5}, m - floor(n/2) = 2")

    # rem:divisor-sharp: d/(m+1) - h_k(1/m) = (k-m)(k-m-1)d/((m+1)k(k+1)) exactly
    for m in range(2, 40):
        d = F(1, m)
        for k in range(1, 10*m):
            assert d/(m+1) - h(k, d) == (k-m)*(k-m-1)*d / ((m+1)*k*(k+1))
    print("rem:divisor-sharp: d/(m+1)-h_k(1/m) = (k-m)(k-m-1)d/((m+1)k(k+1)), 2<=m<40")

# ----------------------------------------------------------------------
# Section 6 (the values ceil(1/D) of Table 4; the units L of Appendix B) and Section 7 (Case 2: the choice of the window [d-a/3, d+2a/3])
# ----------------------------------------------------------------------
def part_b():
    from fractions import Fraction as Fr
    from math import ceil

    # --- sec:window, Reduction to the corners: q = ceil(1/D) at the six rows of tab:S-intervals
    rows = [(Fr(79,280),Fr(1,20)),(Fr(921,3080),Fr(3,56)),(Fr(67,220),Fr(3,55)),
            (Fr(23,60),Fr(1,12)),(Fr(59,140),Fr(1,10)),(Fr(37,84),Fr(3,28))]
    qs=[]
    for D,B in rows:
        q=-((-D.denominator)//D.numerator)  # ceil(1/D)
        qs.append(q)
        assert max(Fr(1,q*(q+1)), D-Fr(1,q)) <= B
    assert qs==[4,4,4,3,3,3]
    print("[sec:window] ceil(1/D) at six rows:", qs, "and max(1/(q(q+1)),D-1/q)<=B")
    # low corners: D=t_m, q=m+1, both terms = B_m
    for m in range(4,200):
        Bm=Fr(1,(m+1)*(m+2)); tm=Fr(1,m+1)+Bm
        q=-((-tm.denominator)//tm.numerator)
        assert q==m+1 and Fr(1,q*(q+1))==Bm and tm-Fr(1,q)==Bm
        L=(m+1)*(m+2); assert L*tm==m+3 and L*Bm==1
    print("[sec:window] t_m: q=m+1, both terms B_m; L=(m+1)(m+2): L t_m=m+3, L B_m=1 (4<=m<200)")
    # rescaling factors used in App. B make LD, LB integral
    Ls={0:[280],1:[3080],2:[220],3:[60],4:[140,280,420],5:[84]}
    for i,(D,B) in enumerate(rows):
        for L in Ls[i]:
            assert (L*D).denominator==1 and (L*B).denominator==1
    print("[sec:window] L*D, L*B integral for the App. B units L")

    # --- sec:relative Case 2 with general split x = d + beta*a
    def B0(d): return max((60*d-11)/Fr(144), d-Fr(1,3))
    def H1(d,b):  # H(d,1/9,d) with x=d+b a, Lipschitz loss (1-b)^2 a
        a=Fr(1,9); y=1+a-d; x=d+b*a
        return (x*x+(b*a)**2)/(2*y)+(1-b)**2*a
    ds=[Fr(1,3),Fr(37,84),Fr(1,2)]
    # beta=2/3 reproduces lem:rel-checks(a)
    assert [2*B0(d)-H1(d,Fr(2,3)) for d in ds]==[Fr(11,4536),Fr(347,766584),Fr(167,3564)]
    # Lipschitz loss: 2*int_0^{(1-b)a} v dv = (1-b)^2 a^2 ; b=2/3 gives a^2/9
    assert (1-Fr(2,3))**2==Fr(1,9)
    # checks hold at beta=3/5 and 2/3 (H1 convex quadratic in beta => all of [3/5,2/3])
    for b in [Fr(3,5),Fr(2,3)]:
        for d in ds: assert H1(d,b) < 2*B0(d), (b,d)
    # leading coefficient in beta of H1 is positive (convexity in beta)
    for d in ds:
        a=Fr(1,9); y=1+a-d
        assert 2*a*a/(2*y)+a>0
    # failures: beta=1/2 at d=1/3, beta=3/4 at d=37/84
    assert H1(Fr(1,3),Fr(1,2)) >= 2*B0(Fr(1,3))
    assert H1(Fr(37,84),Fr(3,4)) >= 2*B0(Fr(37,84))
    # 2/3 not optimal at the binding point d=37/84: beta=3/5 has larger margin
    d=Fr(37,84)
    assert 2*B0(d)-H1(d,Fr(3,5)) > 2*B0(d)-H1(d,Fr(2,3))
    print("[sec:relative Case 2] beta in {3/5,2/3} pass at d=1/3,37/84,1/2; beta=1/2 fails at 1/3, beta=3/4 fails at 37/84;",
          "margins at 37/84: beta=3/5 ->", 2*B0(d)-H1(d,Fr(3,5)), " beta=2/3 ->", 2*B0(d)-H1(d,Fr(2,3)))
    # smallest margin over the three points is larger for beta=3/5 than for beta=2/3
    m35=min(2*B0(d)-H1(d,Fr(3,5)) for d in ds); m23=min(2*B0(d)-H1(d,Fr(2,3)) for d in ds)
    assert m35==Fr(3067,2129400) and m23==Fr(347,766584) and m35>m23
    print("[sec:relative Case 2] smallest margin: beta=3/5 ->", m35, "> beta=2/3 ->", m23)

# ----------------------------------------------------------------------
# Section 8 (remark on the prime staircase at x = 1; the choice of F at p = 7, r = 2, x = 1/2; the bounds mu-bar_k and P_*)
# ----------------------------------------------------------------------
def part_c():
    from fractions import Fraction as Fr

    def Fsum(z, A, b):            # F(A,b) = z * sum_{i>=1} (b - i z A)_+
        s, i = Fr(0), 1
        while b - i*z*A > 0:
            s += z*(b - i*z*A); i += 1
        return s

    def fq(z, A, b):              # f(A,b) = (b - zA/2)_+^2 / (2A)
        return max(Fr(0), b - z*A/2)**2 / (2*A)

    def lhs(r, x, ybar, z, tau, t, Astar, W, P, B):
        D = 1 - x
        U = lambda A: z*(x-P) + (B(z, tau*A, x-(1-tau)*D) + B(z, A, 2-x-2*P))/2
        def M(A):
            extra = (A*t*t/2 - (t-z/2)*(1-r+A-ybar)) if t > 0 else 0
            return z*(ybar-P) + B(z, A, 1-r+A-P) + extra
        A0 = r - 1 + ybar
        Q = (1+z)*(W-P)
        return Q, [2*U(Astar)+z*(ybar-x), U(r-1), U(A0)+M(A0), U(Astar)+M(Astar)]

    # 1. ex:pre-sharp: x=1, P=0, ybar=1, tau=1, B=F, A*=r, t=0,
    #    W = 2/(m+1) sum_{j=0}^m (1-jr/m)_+ : inequalities 1,3,4 equalities, 2 holds.
    cnt = 0
    for m in range(1, 41):
        z = Fr(1, m)
        for r in [Fr(2), Fr(84, 37), Fr(60, 23), Fr(5, 2), Fr(3), Fr(7, 2), Fr(4), Fr(9, 2), Fr(6), Fr(13, 2), Fr(7)]:
            W = Fr(2, m+1)*sum(max(Fr(0), 1 - j*r/m) for j in range(m+1))
            Q, L = lhs(r, Fr(1), Fr(1), z, 1, 0, r, W, Fr(0), Fsum)
            assert L[0] == Q and L[2] == Q and L[3] == Q and L[1] <= Q, (m, r)
            # W = 2 P_p(d)/d with P_p(d) = (1/p) sum_{j=0}^{p-1} (d - j/(p-1))_+
            p, d = m+1, 1/r
            Pp = Fr(1, p)*sum(max(Fr(0), d - Fr(j, p-1)) for j in range(p))
            assert W == 2*Pp/d
            cnt += 1
    print("[sec08 rem:pre-sharp] equality in ineqs 1,3,4 and ineq 2 holds:", cnt, "cases")

    # 2. p=7, r=2, x=1/2 (lem:up-checks(a), p in {5,7} rows): margin 0 with F, negative with f.
    def Pstar(r, x):
        D, u = 1-x, r-2
        return max(Fr(0), D-2*u/3, 3*(2*D-u)/7)
    r, x, m = Fr(2), Fr(1, 2), 6
    z = Fr(1, m)
    Wp = Fr(2, m+1)*sum(max(Fr(0), 1 - j*r/m) for j in range(m+1))
    P = Pstar(r, x)
    QF, LF = lhs(r, x, x, z, 1, 0, r, Wp, P, Fsum)
    Qf, Lf = lhs(r, x, x, z, 1, 0, r, Wp, P, fq)
    assert QF - LF[1] == 0 and Qf - Lf[1] < 0
    print("[sec08 B gloss] p=7,r=2,x=1/2 second ineq margin with F:", QF-LF[1], " with f:", Qf-Lf[1])

    # 3. lem:pre-pair algebra: mubar_k, mubar_1, mubar_2, and the piecewise form of P_*.
    def mubar(k, D, u):
        return D - (D + (k*k-k+1)*u)/(k*k+k+1)
    vals = [Fr(a, b) for a in range(0, 13) for b in (1, 2, 3, 5, 7)]
    for D in vals:
        for u in vals:
            # mubar_k solves u + mu - D = ((2k-1)u - mu)/(k(k+1)) for mu
            for k in range(1, 12):
                mu = mubar(k, D, u)
                assert u + mu - D == ((2*k-1)*u - mu)/(k*(k+1))
                if u <= 3*D/5:
                    assert mu <= D - 2*u/3
                else:
                    assert mu <= max(Fr(0), mubar(2, D, u))
            assert mubar(1, D, u) == (2*D-u)/3 and mubar(2, D, u) == 3*(2*D-u)/7
            assert (D-2*u/3) - mubar(2, D, u) == (3*D-5*u)/21
            Ps = max(Fr(0), D-2*u/3, 3*(2*D-u)/7)
            exp = D-2*u/3 if u <= 3*D/5 else (mubar(2, D, u) if u <= 2*D else Fr(0))
            assert Ps == exp
    print("[sec08 lem:pre-pair] mubar_k identities and piecewise P_* checked on", len(vals)**2, "(D,u) pairs")

# ----------------------------------------------------------------------
# Section 9 (Lemma 9.7(b) equality points, W_11(84/37); the margin table of Lemma 9.7(c),(d); the zeta-coefficients of the case table of Lemma 9.5)
# ----------------------------------------------------------------------
def part_d():
    from fractions import Fraction as F
    if not __debug__: raise RuntimeError('Enable assertions.')

    # ---------- W_0: affine between the knots, values from sec:up-setup ----------
    KN = [F(2), F(84, 37), F(60, 23), F(3)]
    KV = [F(2, 3), F(18, 37), F(10, 23), F(1, 2)]
    def W0(r):
        assert 2 <= r <= 3
        for (a, b), (va, vb) in zip(zip(KN, KN[1:]), zip(KV, KV[1:])):
            if a <= r <= b:
                return va + (vb - va) * (r - a) / (b - a)
    # same as the closed form used by anc/check_small.py
    for r in KN + [F(9, 4), F(5, 2), F(14, 5)]:
        assert W0(r) == max(2 - 2 * r / 3, F(5, 6) - 11 * r / 72, r / 6)

    def Wp(p, r):  # eq:up-Pp
        m = p - 1
        return F(2, p) * sum(max(F(0), 1 - F(j) * r / m) for j in range(m + 1))

    # ---------- item 16: (b) holds with equality at the two inner knots ----------
    assert [Wp(13, r) for r in KN] == [F(7, 13), F(18, 37), F(10, 23), F(5, 13)]
    eq = [r for r in KN if Wp(13, r) == W0(r)]
    assert eq == [F(84, 37), F(60, 23)]
    assert all(Wp(13, r) <= W0(r) for r in KN)
    print('[upchecks(b)] W13 = W0 exactly at r =', ', '.join(map(str, eq)))

    # ---------- item 19 ----------
    assert Wp(11, F(84, 37)) == F(202, 407) and W0(F(84, 37)) == F(18, 37) == F(198, 407)
    print('[up-dense Step 3] W11(84/37) = 202/407 > 18/37 = W0(84/37)')

    # ---------- (c): one entry per bound; margin = (right side) - (left side) ----------
    def c_entries(r):
        W = W0(r); k = 2 - r / 2; g = max(1 - r / 4, (7 - r) / 12)
        E = []  # (name, used in, margin)
        E += [('W>1/3', 'common/sparse', W - F(1, 3)),
              ('4W>=1+kappa', 'sparse', 4 * W - 1 - k),
              ('gamma<=2W-1/2', 'sparse', 2 * W - F(1, 2) - g),
              ('2 (sparse)', 'sparse', 5 * W - 2),
              ('2k+1-W', 'sparse', 5 * W - (2 * k + 1 - W)),
              ('k+1-W+(2k+2W)/3', 'sparse', 5 * W - (k + 1 - W + (2 * k + 2 * W) / 3))]
        for p in (5, 7):
            z = 2 - F(r) / p; a = 2 - z; om = 3 - r; chi = k - z / 2; u = (p - r) / (p - 1)
            psi = max(a, om); phi = (6 - r) / 3
            P = p * W
            E += [(f'k+(p-2)g p={p}', 'tab:up-short-cases row 1', P - (k + (p - 2) * g)),
                  (f'2k+(p-4)g p={p}', 'row 2', P - (2 * k + (p - 4) * g))]
            if p == 5:
                E += [('2k+u5', 'row 3', P - (2 * k + u)),
                      ('z5+max(0,chi)+u5', 'row 10', P - (z + max(0, chi) + u)),
                      ('2 (p=5)', 'row 11', P - 2),
                      ('k+4/3', 'row 11', P - (k + F(4, 3))),
                      ('z5+k', 'row 12', P - (z + k)),
                      ('z5+chi+max{..}', 'rows 13-16',
                       P - (z + chi + max((2 * k + a) / 3, (2 * k + om - chi) / 3, om)))]
            else:
                assert u <= 5 * phi / 6
                E += [('4k-1/4', 'row 4', P - (4 * k - F(1, 4))),
                      ('3k+u7+W-1/2', 'row 5', P - (3 * k + u + W - F(1, 2))),
                      ('3k+1/2', 'row 6', P - (3 * k + F(1, 2))),
                      ('3k+max(u7,W,2k-1)', 'rows 7-9', P - (3 * k + max(u, W, 2 * k - 1))),
                      ('z7+max(0,chi)+max(..)', 'rows 17-18',
                       P - (z + max(0, chi) + max(phi + a / 3, 5 * phi / 6 + 2 * k / 3))),
                      ('z7+chi+W+(6-r)/5+8k/15', 'row 19', P - (z + chi + W + (6 - r) / 5 + 8 * k / 15)),
                      ('z7+(5-r)/2+3/4max{..}', 'rows 20-21',
                       P - (z + (5 - r) / 2 + F(3, 4) * max(2 * psi / 3, (a + om + psi) / 4)))]
        return E

    # script output of anc/check_small.py (minimum slack per (r,p) over the p-list)
    SCRIPT = {(F(2), 5): F(8, 15), (F(2), 7): F(2, 3), (F(84, 37), 5): F(1, 185), (F(84, 37), 7): F(0),
              (F(60, 23), 5): F(0), (F(60, 23), 7): F(5, 1288), (F(3), 5): F(1, 2), (F(3), 7): F(5, 7)}
    for r in KN:
        E = c_entries(r)
        for p in (5, 7):
            sl = [mg for (nm, _, mg) in E if f'p={p}' in nm or (p == 5 and nm in (
                '2k+u5', 'z5+max(0,chi)+u5', '2 (p=5)', 'k+4/3', 'z5+k', 'z5+chi+max{..}')) or (p == 7 and nm in (
                '4k-1/4', '3k+u7+W-1/2', '3k+1/2', '3k+max(u7,W,2k-1)', 'z7+max(0,chi)+max(..)',
                'z7+chi+W+(6-r)/5+8k/15', 'z7+(5-r)/2+3/4max{..}'))]
            assert len(sl) == (8 if p == 5 else 9)
            assert min(sl) == SCRIPT[(r, p)], (r, p, min(sl))
    print('[upchecks(c)] per-(r,p) minima agree with anc/check_small.py')

    names = [nm for nm, _, _ in c_entries(F(2))]
    for i, nm in enumerate(names):
        vals = {r: c_entries(r)[i][2] for r in KN}
        mn = min(vals.values()); assert mn >= 0 and (nm != 'W>1/3' or mn > 0)
        at = [r for r in KN if vals[r] == mn]
        # concave between knots: if two adjacent knots attain the minimum, check midpoint
        flat = []
        for a, b in zip(KN, KN[1:]):
            if a in at and b in at:  # concave, equal ends: constant iff the midpoint attains it
                if c_entries((a + b) / 2)[i][2] == mn: flat.append(f'[{a},{b}]')
        # sanity: no interior point below the knot minimum (concavity check on a grid)
        for a, b in zip(KN, KN[1:]):
            for t in range(1, 8):
                assert c_entries(a + (b - a) * F(t, 8))[i][2] >= mn
        print(f'[upchecks(c)] {nm:26s} min margin {str(mn):>9s} at r = {", ".join(map(str, at))}' + (' (constant on ' + ', '.join(flat) + ')' if flat else ''))

    # ---------- (d) ----------
    DK = [F(1, 3), F(37, 84), F(1, 2)]; DV = [F(1, 16), F(3, 28), F(1, 6)]
    def B0(d):
        for (a, b), (va, vb) in zip(zip(DK, DK[1:]), zip(DV, DV[1:])):
            if a <= d <= b:
                return va + (vb - va) * (d - a) / (b - a)
    for d in DK + [F(2, 5), F(5, 12), F(9, 20)]:
        assert B0(d) == max((60 * d - 11) / 144, d - F(1, 3))
    def d_entries(d):
        B = B0(d); L2 = 2 * d - F(1, 2); L3 = 4 * d - 1; Ls = 2 * d - F(1, 3); w = 1 - 2 * d
        Ls_ = 3 * d - 1 + max(w / 3, w - F(1, 9))
        return [('d<6B', 6 * B - d), ('L2<=4B', 4 * B - L2), ('L2+d<=8B', 8 * B - L2 - d),
                ('3d/2-1/4<=4B', 4 * B - (3 * d / 2 - F(1, 4))), ('5d-1<=12B', 12 * B - (5 * d - 1)),
                ('L2+L3/3<=6B', 6 * B - L2 - L3 / 3), ('Ls+L*+(L*+L2)/2<=12B', 12 * B - (Ls + Ls_ + (Ls_ + L2) / 2)),
                ('3d-2/3+max(..)<=9B', 9 * B - (3 * d - F(2, 3) + max(Ls / 2, (Ls / 2 + 3 * d - 1) / 2))),
                ('13d/3-17/18<=9B', 9 * B - (13 * d / 3 - F(17, 18)))]
    for i in range(9):
        nm = d_entries(DK[0])[i][0]
        vals = {d: d_entries(d)[i][1] for d in DK}
        mn = min(vals.values()); assert mn >= 0 and (i != 0 or mn > 0)
        at = [d for d in DK if vals[d] == mn]
        flat = []
        for a, b in zip(DK, DK[1:]):
            if a in at and b in at and d_entries((a + b) / 2)[i][1] == mn: flat.append(f'[{a},{b}]')
            for t in range(1, 8):
                assert d_entries(a + (b - a) * F(t, 8))[i][1] >= mn
        print(f'[upchecks(d)] {nm:24s} min margin {str(mn):>7s} at d = {", ".join(map(str, at))}' + (' (constant on ' + ', '.join(flat) + ')' if flat else ''))

    # ---------- zeta-coefficients of the short-support rows (affine pieces in zeta) ----------
    # each bound as a function of (zeta, r); alpha = 2 - zeta, chi = kappa - zeta/2.
    def rows(z, r):
        k = 2 - r / 2; a = 2 - z; om = 3 - r; chi = k - z / 2; phi = (6 - r) / 3; psi = max(a, om)
        W = W0(r)
        return {'row10': z + max(0, chi) + (5 - r) / 4,
                'row13/15': z + chi + (2 * k + a) / 3, 'row14': z + chi + (2 * k + om - chi) / 3, 'row16': z + chi + om,
                'row12': z + k,
                'row17': z + max(0, chi) + phi + a / 3, 'row18': z + max(0, chi) + 5 * phi / 6 + 2 * k / 3,
                'row19': z + chi + W + (6 - r) / 5 + 8 * k / 15,
                'row20': z + (5 - r) / 2 + F(3, 4) * (2 * psi / 3), 'row21': z + (5 - r) / 2 + F(3, 4) * (a + om + psi) / 4,
                'row11a(interm.)': z / 3 + F(4, 3), 'row11b(interm.)': k - z / 6 + F(4, 3)}
    EXACT = {'row13/15': F(1, 6), 'row14': F(2, 3), 'row16': F(1, 2), 'row12': F(1), 'row19': F(1, 2), 'row11a(interm.)': F(1, 3), 'row11b(interm.)': F(-1, 6)}
    LOWER = {'row10': F(1, 2), 'row17': F(1, 6), 'row18': F(1, 2), 'row20': F(1, 2), 'row21': F(5, 8)}
    for r in KN + [F(5, 2)]:
        grid = [F(j, 40) for j in range(0, 81)]  # zeta in [0, 2]
        for key in EXACT:
            for z0, z1 in zip(grid, grid[1:]):
                assert (rows(z1, r)[key] - rows(z0, r)[key]) / (z1 - z0) == EXACT[key], (key, r)
        for key in LOWER:
            sl = [(rows(z1, r)[key] - rows(z0, r)[key]) / (z1 - z0) for z0, z1 in zip(grid, grid[1:])]
            assert min(sl) >= LOWER[key], (key, r)
    print('[up-short table] zeta-coefficients confirmed:', {**{k: str(v) for k, v in EXACT.items()},
                                                           **{k: '>=' + str(v) for k, v in LOWER.items()}})

# ----------------------------------------------------------------------
# Section 11 (reworded steps in the proof of the bottom lemma)
# ----------------------------------------------------------------------
def part_e():
    from fractions import Fraction as Fr
    if not __debug__: raise RuntimeError("Enable assertions")
    # psi_j = q h_j(1/q) = (2j-q)/(j(j+1)), h_j(d) = (2jd-1)/(j(j+1)); psi_{j+1}-psi_j = 2(q-j)/(j(j+1)(j+2))
    for q in [Fr(a,7) for a in range(1,200)]:
        psi=lambda j:(2*j-q)/(j*(j+1))
        for j in range(1,40):
            h=(2*j*(1/q)-1)/(j*(j+1))
            assert q*h==psi(j)
            assert psi(j+1)-psi(j)==2*(q-j)/(j*(j+1)*(j+2))
        k=q//1+1
        assert max(psi(j) for j in range(1,60))==psi(k)
    # slope step: k = floor(r/p)+1 => pk >= n+1 and p^2 k(k+1) >= n+1, for r in [n, n+1)
    cnt=0
    for n in range(3,100):
        for p in range(3,102,2):
            for r in (Fr(n), n+Fr(2,n+3), n+Fr(1,2), n+Fr(999,1000)):
                k=(r/p)//1+1
                assert p*k>r and p*k>=n+1 and p*p*k*(k+1)>=n+1; cnt+=1
    print('sec10 lem:sm-bottom psi/slope checks', cnt)

# ----------------------------------------------------------------------
# Section 12 (table of W-tilde at the knots; remark on the prime staircase at the vertex; concavity endpoints; why tau < 1 near x = 1/2)
# ----------------------------------------------------------------------
def part_f():
    from fractions import Fraction as Q
    if not __debug__:
        raise RuntimeError("Enable assertions (do not run with -O).")

    # --- tab:lg-Wtilde (proof of prop:lg-dense-middle): W_* and \widetilde W at the knots of R.
    def Wstar(r):
        """W_* of the proof of prop:lg-dense-middle (pieces [3,4), [4,5], (5,6])."""
        if 3 <= r < 4:
            return max(2 - r/2, (28 - r)/69)
        if 4 <= r <= 5:
            return max(2 - 2*r/5, r/15)
        assert 5 < r <= 6
        return max(2 - r/3, r/21)

    R = [Q(3), Q(220, 67), Q(4), Q(30, 7), Q(5), Q(21, 4), Q(6)]
    Wt = {r: Wstar(r) for r in R}
    Wt[Q(4)] = Q(28 - 4, 69)                     # left limit of W_* at r = 4
    assert Wt[Q(4)] == max(2 - Q(4)/2, (28 - Q(4))/69) == Q(8, 23)
    table = [Q(1, 2), Q(24, 67), Q(8, 23), Q(2, 7), Q(1, 3), Q(1, 4), Q(2, 7)]
    assert [Wt[r] for r in R] == table, [Wt[r] for r in R]
    # the two lines of each piece meet at the interior knots 220/67, 30/7, 21/4
    assert 2 - Q(220, 67)/2 == (28 - Q(220, 67))/69 == Q(24, 67)
    assert 2 - 2*Q(30, 7)/5 == Q(30, 7)/15 == Q(2, 7)
    assert 2 - Q(21, 4)/3 == Q(21, 4)/21 == Q(1, 4)
    # at r = 5 both adjacent formulas give 1/3
    assert max(2 - 2*Q(5)/5, Q(5)/15) == max(2 - Q(5)/3, Q(5)/21) == Q(1, 3)
    # on [4,30/7]: chord (4,8/23)-(30/7,2/7) lies below the line 2-2r/5 (affine, compare at ends)
    assert Q(8, 23) <= 2 - 2*Q(4)/5 and Q(2, 7) <= 2 - 2*Q(30, 7)/5
    # \widetilde W <= W_* at a fine grid (sanity, exact)
    def Wtilde(r):
        for a, b in zip(R, R[1:]):
            if a <= r <= b:
                return Wt[a] + (r - a)*(Wt[b] - Wt[a])/(b - a)
    for k in range(0, 3001):
        r = 3 + Q(k, 1000)
        if r == 4:
            continue  # W_* jumps up at 4; \widetilde W(4) = left limit
        assert Wtilde(r) <= Wstar(r), r
    print("[sec11 tab:lg-Wtilde] values", [str(Wt[r]) for r in R], "passed")

    # --- rem:lg-prime-vertex: prime staircase, L_i = V_i = (1-it)_+, Theta = p*2P_p(d)/d = 2 + Z(t)
    def P(p, d):
        return sum(max(Q(0), d - Q(j, p - 1)) for j in range(p)) / p
    for p in (11, 13, 17, 19, 23, 101):
        m = p - 1
        for r in (Q(6), Q(13, 2), Q(7), Q(10), Q(p), Q(p) + Q(1, 2)):
            d, t = 1/r, r/m
            # layers of the source M={(s,g): s >= j(g)/m} over Z/pZ, projected to H={0}:
            # X_i = [i/m, oo); normalized mass r*Leb([i/m,d]) = (1-it)_+
            L = [r*max(Q(0), d - Q(i, m)) for i in range(m + 1)]
            assert L == [max(Q(0), 1 - i*t) for i in range(m + 1)]
            Theta = 2*sum(L)
            assert Theta == p*2*P(p, d)/d
            Z = 2*sum(max(Q(0), 1 - i*t) for i in range(1, m + 2))
            assert Theta == 2 + Z
    print("[sec11 rem:lg-prime-vertex] Theta = p*2P_p(d)/d = 2+Z(t): passed")

    # --- proof of prop:lg-sparse-long: endpoint checks of the concave j -> j(n-j+1)
    for n in range(7, 400):
        jmax = Q(n + 2, 2)
        f = lambda j: j*(n - j + 1)
        assert f(2) - (n + 3) == n - 5 >= 0
        assert f(jmax) - (n + 3) == Q(n*n - 2*n - 12, 4) >= 0
        assert 2*f(3) - 3*(n + 3) == 3*(n - 7) >= 0
        assert 2*f(jmax) - 3*(n + 3) == Q(n*n - 4*n - 18, 2) >= 0
        for j in range(2, (n + 3 + 1)//2 + 1):
            if j < Q(n + 3, 2):
                assert f(j) >= n + 3 and (j < 3 or 2*f(j) >= 3*(n + 3))
    print("[sec11 prop:lg-sparse-long] concavity endpoints (n>=7): passed")

    # --- proof of prop:lg-dense-middle, "Why four cases": with B=f, tau=1, x=ybar=1/2, z=0, P=0,
    # U(r) = (f(r,1/2)+f(r,3/2))/2 with f(A,b)=b^2/(2A) at z=0, so 2U(r) = 5/(4r); fails at r=220/67.
    def f0(A, b):
        return max(Q(0), b)**2/(2*A)
    r = Q(220, 67)
    U = (f0(r, Q(1, 2)) + f0(r, Q(3, 2)))/2
    assert 2*U == 5/(4*r) == Q(67, 176) > Q(24, 67) == Wt[r]
    assert 2*U - Wt[r] == Q(265, 11792)
    # with tau = 1/3 the first B-term is f(r/3, x-(2/3)D) = f(r/3, 1/6): the inequality holds at this vertex
    U3 = (f0(r/3, Q(1, 2) - Q(2, 3)*Q(1, 2)) + f0(r, Q(3, 2)))/2
    assert 2*U3 <= Wt[r]
    print("[sec11 prop:lg-dense-middle] tau=1 fails at x=1/2, r=220/67, z=0 (67/176 > 24/67): passed")

# ----------------------------------------------------------------------
# Appendix C (Case 2: P_k(j/k) - S_k(j/k) = j(k-j)/(k^2(k^2-1)))
# ----------------------------------------------------------------------
def part_g():
    from fractions import Fraction as F
    def P(m, t):  # P_m(t) = (1/m) sum_{i<m} (t - i/(m-1))_+
        return sum(max(F(0), t-F(i, m-1)) for i in range(m))/m
    def S(k, t):  # Leb(U_k cap [0,t]), bands (j/(k+1), j/k)
        return sum(max(F(0), min(t, F(j, k))-F(j, k+1)) for j in range(1, k+1))
    for k in range(2, 41):
        assert P(k, F(1)) == S(k, F(1)) == F(1, 2)
        for j in range(1, k):
            t = F(j, k)
            assert F(j-1, k-1) < t < F(j, k-1)
            assert [i for i in range(k) if F(i, k-1) < t] == list(range(j))
            assert F(j-1, k-1)+F(j+1, k+1) == F(2*(j*k-1), k*k-1)
            assert P(k, t) == F(j*j, k*k)-F(j*(j-1), 2*k*(k-1))
            assert S(k, t) == F(j*(j+1), 2*k*(k+1)) == P(k+1, t)
            d = F(j*(k-j), k*k*(k*k-1))
            assert P(k, t)-S(k, t) == d > 0
            # equals the reviewer's convexity slack (1/(k+1))(j/k)(j/k-(j-1)/(k-1))
            assert d == F(1, k+1)*F(j, k)*(F(j, k)-F(j-1, k-1))
    print('[appC, prop:sharp-lower Case 2] P_k(j/k)-S_k(j/k) = j(k-j)/(k^2(k^2-1)) > 0 for 2<=k<=40, 1<=j<k: passed')


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    part_f()
    part_g()
