# ---- norm candidates and adjoint helpers (added for the norm finding)
def norm_true(X):
    # Albert determinant in the module slot layout (Baez, The Octonions,
    # node "OP2 and the Exceptional Jordan Algebra", mapped to this layout):
    # triple term 2Re(x2 x0 conj(x1))
    d, x = slots27(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n = n - d[i] * odot_frac(x[i], x[i])
    return n + 2 * omul(omul(x[2], x[0]), oconj(x[1]))[0]


def their_jsharp_mine(X):
    # the module jsharp formula, implemented independently
    d, x = slots27(X)
    out = [F(0)] * 27
    for i in range(3):
        out[i] = d[(i + 1) % 3] * d[(i + 2) % 3] - odot_frac(x[i], x[i])
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = u[t] - d[i] * x[i][t]
    return tuple(out)


def sharp_grad(normf, X):
    # polarization adjoint of normf via the gradient (T-gram is diag(1,1,1,2..2))
    Ne = []
    for j in range(27):
        e = [F(0)] * 27
        e[j] = F(1)
        Ne.append(normf(tuple(e)))
    out = []
    for j in range(27):
        ep = list(X)
        ep[j] = ep[j] + 1
        em = list(X)
        em[j] = em[j] - 1
        lin = (normf(tuple(ep)) - normf(tuple(em))) * F(1, 2) - Ne[j]
        g = 1 if j < 3 else 2
        out.append(lin * F(1, g))
    return tuple(out)


def slot_perm27(X, perm):
    d, x = slots27(X)
    M = jmat27(X)
    N = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    nd = tuple(N[i][i][0] for i in range(3))
    return mk27(nd, N[1][2], N[0][2], N[0][1])


def crossH(X, Y):
    return jsub(jsub(their_jsharp_mine(jadd(X, Y)), their_jsharp_mine(X)),
                their_jsharp_mine(Y))


def cup3H(X, Y, Z):
    return T_j(crossH(X, Y), Z)


def starH(X, Y):
    Z = crossH(X, Y)
    return jsub(jscale(jtr(Z) * F(1, 2), ONE27), Z)


def chartH(A, B, C):
    return [ONE27, A, B, C, starH(A, B), starH(B, C), starH(C, A)]


def datasetH(V):
    out = []
    for i, j, k in combinations_with_replacement(range(7), 3):
        out.append(cup3H(V[i], V[j], V[k]))
    return tuple(out)


def stage_D():
    print("== Stage D: Albert machinery, norm finding, 84-table, phi and psi ==")
    import random
    rng = random.Random(4242)

    def rnd27():
        return tuple(F(rng.randint(-2, 2)) for _ in range(27))

    perms6 = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    # ---- finding evidence: automorphism invariance and the characteristic equation
    bad_inv_true = 0
    bad_inv_mod = 0
    for _ in range(20):
        X = rnd27()
        for p in perms6:
            Y = slot_perm27(X, p)
            if norm_true(Y) != norm_true(X):
                bad_inv_true += 1
            if norm_dir(Y) != norm_dir(X):
                bad_inv_mod += 1
    print("   slot-perm invariance failures (of 120): true norm %d, module norm %d"
          % (bad_inv_true, bad_inv_mod))
    check("true norm invariant under slot-permutation automorphisms",
          bad_inv_true == 0)
    check("module norm NOT invariant under slot-permutation automorphisms (finding)",
          bad_inv_mod > 0)
    bad_ch_true = 0
    bad_ch_mod = 0
    for _ in range(20):
        X = rnd27()
        X2, _ = jordan27(X, X)
        X3, _ = jordan27(X, X2)
        T = jtr(X)
        S = (T * T - jtr(X2)) * F(1, 2)
        R = jadd(jsub(X3, jscale(T, X2)), jscale(S, X))
        Rt = jsub(R, jscale(norm_true(X), ONE27))
        Rh = jsub(R, jscale(norm_dir(X), ONE27))
        if any(c != 0 for c in Rt):
            bad_ch_true += 1
        if any(c != 0 for c in Rh):
            bad_ch_mod += 1
    print("   characteristic equation failures (of 20): true norm %d, module norm %d"
          % (bad_ch_true, bad_ch_mod))
    check("true norm satisfies the characteristic equation", bad_ch_true == 0)
    check("module norm violates the characteristic equation (finding)",
          bad_ch_mod > 0)
    Xh = mk27((0, 0, 0), obasis(1), obasis(2), obasis(3))
    print("   hand example mk((0,0,0),e1,e2,e3): module norm %s, true norm %s"
          % (norm_dir(Xh), norm_true(Xh)))
    check("hand example: module norm -2 vs true norm +2 (finding)",
          norm_dir(Xh) == F(-2) and norm_true(Xh) == F(2))
    # ---- adjoint coherence
    bad_adj_true = 0
    bad_adj_mod = 0
    bad_jsharp_diff = 0
    for _ in range(6):
        X = rnd27()
        Pt, _ = jordan27(X, sharp27(X))
        if Pt != jscale(norm_true(X), ONE27):
            bad_adj_true += 1
        Ph, _ = jordan27(X, their_jsharp_mine(X))
        if Ph != jscale(norm_dir(X), ONE27):
            bad_adj_mod += 1
        if their_jsharp_mine(X) != sharp27(X):
            bad_jsharp_diff += 1
    check("true adjoint satisfies the adjugate identity X o X# = N ONE",
          bad_adj_true == 0)
    check("module jsharp fails the adjugate identity for the module norm (finding)",
          bad_adj_mod > 0)
    check("module jsharp differs from the true adjoint (finding)",
          bad_jsharp_diff > 0)
    bad_spot = 0
    for _ in range(2):
        X = rnd27()
        if sharp27(X) != sharp_grad(norm_true, X):
            bad_spot += 1
        if their_jsharp_mine(X) != sharp_grad(norm_dir, X):
            bad_spot += 1
    check("adjoints match polarization gradients (spot check)", bad_spot == 0)
    # ---- machinery validation on random points (both machineries)
    bad = 0
    for _ in range(20):
        X = rnd27()
        Y = rnd27()
        Z = rnd27()
        if T_j(X, Y) != T_direct(X, Y):
            bad += 1
        if cup3(X, X, X) != 6 * norm_true(X):
            bad += 1
        if cup3H(X, X, X) != 6 * norm_dir(X):
            bad += 1
        if cup3(X, Y, Z) != cup3(Y, X, Z) or cup3(X, Y, Z) != cup3(X, Z, Y):
            bad += 1
        if cup3H(X, Y, Z) != cup3H(Y, X, Z) or cup3H(X, Y, Z) != cup3H(X, Z, Y):
            bad += 1
        if T_j(sharp27(X), X) != 3 * norm_true(X):
            bad += 1
        if T_j(their_jsharp_mine(X), X) != 3 * norm_dir(X):
            bad += 1
        if cross27(X, Y) != cross27(Y, X):
            bad += 1
        if crossH(X, Y) != crossH(Y, X):
            bad += 1
    check("both machineries internally consistent on 20 random triples", bad == 0)
    # ---- phi and psi alternation (pure Im O, independent of the norm)
    bad = 0
    for _ in range(20):
        us = [tuple(F(rng.randint(-2, 2)) for _ in range(7)) for _ in range(4)]
        if phi3(us[0], us[1], us[2]) != -phi3(us[1], us[0], us[2]):
            bad += 1
        if psi4(us[0], us[1], us[2], us[3]) != -psi4(us[1], us[0], us[2], us[3]):
            bad += 1
        if psi4(us[0], us[1], us[2], us[3]) != -psi4(us[0], us[1], us[3], us[2]):
            bad += 1
    check("phi alternating 3-form and psi alternating 4-form on random inputs",
          bad == 0)
    # ---- chart points of the frontier configuration
    A0 = mk27((1, 0, -1))
    B0 = mk27((0, 0, 0), obasis(0), obasis(0), obasis(1))
    C0 = mk27((0, 0, 0), obasis(2), obasis(4), obasis(6))
    machineries = [("TRUE", chart27, dataset84), ("MODULE", chartH, datasetH)]
    tables = {}
    for name, chartf, dataf in machineries:
        d0 = dataf(chartf(A0, B0, C0))
        tables[name] = d0
        check("84-entry table computed (%s machinery)" % name, len(d0) == 84)
        moved_counts = []
        for j in (6, 16, 26):
            even = True
            for t in range(1, 8):
                dp = dataf(chartf(A0, B0, perturb27(C0, j, t)))
                dm = dataf(chartf(A0, B0, perturb27(C0, j, -t)))
                if dp != dm:
                    even = False
            check("table even in t on dir j=%d at t=1..7 (%s)" % (j, name), even)
            d1 = dataf(chartf(A0, B0, perturb27(C0, j, 1)))
            moved = sum(1 for i in range(84) if d1[i] != d0[i])
            moved_counts.append(moved)
            check("table moves with t on dir j=%d (%s)" % (j, name), moved > 0)
        print("   moved counts (%s machinery): %s" % (name, moved_counts))
        check("moved counts are (12, 3, 12) (%s machinery)" % name,
              tuple(moved_counts) == (12, 3, 12))
        V = [[F(t) ** p for p in range(7)] for t in range(7)]
        Vinv = mat_inv_frac(V)
        check("Vandermonde inverse computed (%s)" % name, Vinv is not None)
        for j in (6, 16, 26):
            tabs = [dataf(chartf(A0, B0, perturb27(C0, j, t))) for t in range(7)]
            odd_bad = 0
            high_bad = 0
            maxdeg = -1
            for e in range(84):
                vals = [tabs[t][e] for t in range(7)]
                coeffs = [sum(Vinv[p][q] * vals[q] for q in range(7))
                          for p in range(7)]
                if coeffs[1] != 0 or coeffs[3] != 0 or coeffs[5] != 0:
                    odd_bad += 1
                if coeffs[4] != 0 or coeffs[6] != 0:
                    high_bad += 1
                for p in range(6, -1, -1):
                    if coeffs[p] != 0:
                        if p > maxdeg:
                            maxdeg = p
                        break
            print("   dir j=%d (%s): max entry degree %d" % (j, name, maxdeg))
            check("dir j=%d: every entry has zero odd part in t (%s)" % (j, name),
                  odd_bad == 0)
            check("dir j=%d: every entry has degree at most 2 (%s)" % (j, name),
                  high_bad == 0 and maxdeg <= 2)
        bad = 0
        for j in (6, 16, 26):
            def refl(X, jj=j):
                Y = list(X)
                Y[jj] = -Y[jj]
                return tuple(Y)
            if refl(A0) != A0 or refl(B0) != B0:
                bad += 1
            for t in (1, 2):
                d1 = dataf(chartf(A0, B0, perturb27(C0, j, t)))
                d2 = dataf(chartf(refl(A0), refl(B0), refl(perturb27(C0, j, t))))
                if d1 != d2:
                    bad += 1
        check("reflection fixes A0 and B0 and leaves the table invariant (%s)"
              % name, bad == 0)
    check("module machinery table differs from true machinery table (finding)",
          tables["TRUE"] != tables["MODULE"])
    # ---- phi kill gate on the collision quadruple (pure Im O)
    b3 = im7(1)
    c1 = im7(2)
    c2 = im7(4)
    c3 = im7(6)
    shifts = [(im7(3), 0), (im7(5), 1), (im7(7), 2)]
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    allblind = True
    base_vals = None
    for (sh, pos) in shifts:
        vals = []
        for t in (0, 1, 2):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            row = [phi3(args[a], args[b], args[c]) for (a, b, c) in triples]
            vals.append(row)
        for ri in range(4):
            v0, v1, v2 = vals[0][ri], vals[1][ri], vals[2][ri]
            if v2 - v1 != v1 - v0 or v1 - v0 != 0:
                allblind = False
        if pos == 0:
            base_vals = tuple(vals[0])
    check("all four phi values linear in t with slope 0 on all 3 directions",
          allblind)
    check("phi values at t=0 are (0,0,0,1)", base_vals == (F(0), F(0), F(0), F(1)))
    print("   VERDICT 3B-phi: associative 3-form sign recovery REFUTED (slope 0)")
    bad = 0
    slotvals = []
    for j in (6, 16, 26):
        vals = set()
        for t in (1, 2, 3):
            for s in (1, -1):
                Ct = perturb27(C0, j, s * t)
                d, x = slots27(Ct)
                vals.add(phi3(tuple(x[0][1:]), tuple(x[1][1:]), tuple(x[2][1:])))
        slotvals.append(sorted(vals))
        if len(vals) != 1:
            bad += 1
    check("phi on slots of C0 +- t e_j constant on all 3 dirs", bad == 0)
    check("the constant slot phi value is 1 on all 3 dirs",
          all(v == [F(1)] for v in slotvals))
    # ---- psi 4-form upgrade (pure Im O)
    slopes = []
    intercepts = []
    for (sh, pos) in shifts:
        vals = []
        for t in (0, 1, 2, 3):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            vals.append(psi4(args[0], args[1], args[2], args[3]))
        lin = all(vals[i + 1] - vals[i] == vals[1] - vals[0] for i in range(3))
        check("psi linear in t on dir pos %d" % pos, lin)
        intercepts.append(vals[0])
        slopes.append(vals[1] - vals[0])
    print("   psi intercepts %s slopes %s" % (intercepts, slopes))
    check("psi vanishes at t=0 on all dirs", tuple(intercepts) == (F(0),) * 3)
    check("psi slopes (-1,-1,+1), i.e. psi = -t, -t, +t",
          tuple(slopes) == (F(-1), F(-1), F(1)))
    q8 = tuple((-4) * s for s in slopes)
    check("Q8 = -4 psi has slopes (4,4,-4)", q8 == (F(4), F(4), F(-4)))
    print("   VERDICT 3B-psi: coassociative 4-form upgrade PROVED")
    framed = []
    for dd in (3, 5, 7):
        s = F(0)
        for j in (2, 4, 6):
            s = s + phi3(im7(1), im7(dd), im7(j))
        framed.append((-4) * s)
    print("   framed reading -4 sum phi(e1,e_d,e_j): %s" % (framed,))
    check("framed phi reading slopes (4,4,-4) match Q8",
          tuple(framed) == (F(4), F(4), F(-4)))
    sign = None
    consistent = True
    nzero = 0
    for quad in combinations(range(7), 4):
        comp = [i for i in range(7) if i not in quad]
        pv = psi4(im7(quad[0] + 1), im7(quad[1] + 1), im7(quad[2] + 1),
                  im7(quad[3] + 1))
        fv = phi3(im7(comp[0] + 1), im7(comp[1] + 1), im7(comp[2] + 1))
        if fv == 0:
            if pv != 0:
                consistent = False
            nzero += 1
            continue
        ratio = pv * fv ** -1
        if sign is None:
            sign = ratio
        elif ratio != sign:
            consistent = False
    print("   Hodge dual ratio psi per phi: %s (zero-phi quads: %d)" % (sign, nzero))
    check("psi = -phi on Hodge-complementary basis triples (35 quads)",
          consistent and sign == F(-1))
    bad = 0
    for (sh, pos) in shifts:
        coord = [i for i in range(7) if sh[i] != 0][0]
        for t in (1, 2):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            sargs = list(args)
            flipped = list(args[pos + 1])
            flipped[coord] = -flipped[coord]
            sargs[pos + 1] = tuple(flipped)
            for (a, b, c) in triples:
                if phi3(sargs[a], sargs[b], sargs[c]) != phi3(args[a], args[b], args[c]):
                    bad += 1
            if psi4(sargs[0], sargs[1], sargs[2], sargs[3]) != -psi4(
                    args[0], args[1], args[2], args[3]):
                bad += 1
    check("collision involution leaves phi invariant and flips psi", bad == 0)
    bad = 0
    for _ in range(20):
        us = [tuple(F(rng.randint(-2, 2)) for _ in range(7)) for _ in range(3)]
        if phi3(tuple(-x for x in us[0]), tuple(-x for x in us[1]),
                tuple(-x for x in us[2])) != -phi3(us[0], us[1], us[2]):
            bad += 1
    check("full conjugation (-Id on Im O, det -1) scales phi by exactly -1",
          bad == 0)
    counts = []
    for k in range(7):
        cnt = 0
        for (a, b, c) in combinations(range(7), 3):
            ua = im7(a + 1)
            ub = im7(b + 1)
            uc = im7(c + 1)

            def neg(v, kk=k):
                w = list(v)
                w[kk] = -w[kk]
                return tuple(w)
            if phi3(neg(ua), neg(ub), neg(uc)) != -phi3(ua, ub, uc):
                cnt += 1
        counts.append(cnt)
    print("   coordinate-reflection phi non-equivariance counts: " + str(counts))
    check("some coordinate reflection does NOT scale phi by det (count > 0)",
          any(c > 0 for c in counts))


