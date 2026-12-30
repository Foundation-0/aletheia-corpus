# mutations that force every block to be rebuilt; they run on one certificate only
SLOW_RUN = Fraction(8)
SLOW = ('orbits: annihilator', 'orbits: the pair', 'orbits: two seeds', 'triplets: ', 'group: two elements', 'blocks: the sectors')
SAMPLE = 997            # the mutated rule sets are compared with the CAR on every 997th product


def check_rules(c, rules):
    check_group(rules)
    check_model(rules)
    s = [(sec, (c['triplets'] if sec == 2 else c['seeds'])[a], move_seed(rules.group[k], (c['triplets'] if sec == 2 else c['seeds'])[d]))
         for sec, a, d, k in product_list(c['seeds'], c['triplets'])[::SAMPLE]]
    # products of a string with itself always contract, so every contraction rule is exercised
    s += [(sec, z, z) for sec in (0, 1) for z in c['seeds'] if len(z[0]) <= 1][:40] + [(2, z, z) for z in c['triplets']][:20]
    check_products(s, rules)


def verify(c, claim, engine):
    B, info = engine.bound(c)
    if B != claim:
        raise Reject('proves %s, %s the claim' % (dec(B, 15), 'below' if B < claim else 'above'))
    return B, info


# ----------------------------------------------------------------------------------------------- U = 0 and the variational energies
def arctan_inverse(n, terms):
    """partial sum of arctan(1/n) = sum (-1)^k / ((2k+1) n^(2k+1)): below arctan for an even number of terms, above for an odd one"""
    return sum(Fraction((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(terms))


def pi_lower():
    """Machin: (5 + i)^4 (239 - i) = 2 * 13^4 * (1 + i) up to the real factor below, so pi/4 = 4 arctan(1/5) - arctan(1/239)"""
    x, y = 1, 0
    for a, b in ((5, 1),) * 4 + ((239, -1),):
        x, y = x * a - y * b, x * b + y * a
    need(x == y and x > 0, 'Machin formula')
    need(4 * Fraction(1, 5) < 1, 'the angle is smaller than one, so no multiple of 2 pi is missed')
    v = 16 * arctan_inverse(5, 16) - 4 * arctan_inverse(239, 5)
    need(v > Fraction(3141592653589793, 10 ** 15), 'pi > 3.141592653589793')
    return Fraction(3141592653589793, 10 ** 15)


def free_energy_lower():
    return -16 / pi_lower() ** 2


def hartree_fock(u, q, order):
    """upper bound of e_std(u), all u, from the antiferromagnetic Slater determinant that fills the lower band of
           sum_k e_k c+_k c_k - g * (staggered spin),     e_k = -2 (cos k1 + cos k2),  w_k = sqrt(e_k^2 + g^2),  g = (8/q - q)/2 > 0.
    Per site it has density one, hopping energy -<e^2/w>, sublattice spin densities 1/2 +- m with m = g <1/w> / 2, and, by Wick's
    theorem without spin mixing, double occupancy 1/4 - m^2, where < > is the average over the Brillouin zone.
    With x = e^2 in [0, 16] and s = (8/q + q)/2 one has s^2 = g^2 + 8 and 1/w = (s^2 + (x - 8))^(-1/2).  All even derivatives of
    this function of x are positive, so its Taylor polynomial of odd order at x = 8 lies below it; <x^n> = binom(2n, n)^2 exactly
    (closed walks of length 2n).  Hence lower bounds of <1/w> and <e^2/w>, and an upper bound of the energy."""
    need(order % 2 == 1 and q > 0, 'odd order')
    g, s = (8 / q - q) / 2, (8 / q + q) / 2
    need(g > 0 and s * s == g * g + 8, 'parametrisation')
    moment = [math.comb(2 * n, n) ** 2 for n in range(order + 2)]
    shifted = [sum(math.comb(k, j) * moment[j] * (-8) ** (k - j) for j in range(k + 1)) for k in range(order + 2)]
    a, b = (s * s).numerator, (s * s).denominator
    t0 = t1 = 0
    for k in range(order + 1):          # binom(-1/2, k) = (-1)^k binom(2k, k) / 4^k
        z = (-1) ** k * math.comb(2 * k, k) * 4 ** (order - k) * b ** k * a ** (order - k)
        t0 += z * shifted[k]
        t1 += z * (shifted[k + 1] + 8 * shifted[k])
    d = (4 * a) ** order
    inverse, kinetic = Fraction(t0, d) / s, Fraction(t1, d) / s
    m = g * inverse / 2
    need(0 < m < Fraction(1, 2) and kinetic > 0, 'range')
    return -kinetic + u * (Fraction(1, 4) - m * m), m


def check_moments():
    """binom(2n, n)^2 counts the closed walks of length 2n on the square lattice"""
    walk = {(0, 0): 1}
    for n in range(1, 13):
        new = {}
        for (x, y), v in walk.items():
            for z in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)):
                new[z] = new.get(z, 0) + v
        walk = new
        if n % 2 == 0:
            need(walk[0, 0] == math.comb(n, n // 2) ** 2, 'walk count')


def down(q, digits=12):
    """decimal display rounded towards minus infinity, for lower bounds"""
    n = q.numerator * 10 ** digits // q.denominator
    return '%s%d.%0*d' % ('-' if n < 0 else '', abs(n) // 10 ** digits, digits, abs(n) % 10 ** digits)


def up(q, digits=12):
    """decimal display rounded towards plus infinity, for upper bounds"""
    s = down(-q, digits)
    return s[1:] if s[0] == '-' else s if not int(s.replace('.', '')) else '-' + s


# -------------------------------------------------------------------------------------------------------- envelope and double occupancy
def hull(points):
    """vertices of the least concave majorant of the certified points"""
    out = []
    for p in sorted(points.items()):
        while len(out) > 1 and (out[-1][1] - out[-2][1]) * (p[0] - out[-2][0]) <= (p[1] - out[-2][1]) * (out[-1][0] - out[-2][0]):
            out.pop()
        out.append(p)
    return out


def envelope(vertices, u):
    for (a, la), (b, lb) in zip(vertices, vertices[1:]):
        if a <= u <= b:
            return ((b - u) * la + (u - a) * lb) / (b - a)
    raise Reject('outside the certified interval')


def check_envelope(points, vertices):
    need(all(u in points and points[u] == v for u, v in vertices), 'every vertex is a certified point')
    slopes = [(lb - la) / (b - a) for (a, la), (b, lb) in zip(vertices, vertices[1:])]
    need(all(x > y for x, y in zip(slopes, slopes[1:])), 'the envelope must be concave')
    need(all(envelope(vertices, u) >= v for u, v in points.items()), 'the envelope must lie above the certified points')
    return slopes


def bracket(points, u, top):
    """best lower and upper bound of D(u), with the couplings used"""
    low = max(((v - top) / (w - u), w) for w, v in points.items() if w > u)
    high = min(((top - v) / (u - w), -w) for w, v in points.items() if w < u)
    return low[0], low[1], high[0], -high[1]


def check_bracket(points, u, top, low, high):
    """the two inequalities L(w) <= top + (w - u) D written out for the end points of the claimed bracket"""
    need(any(w > u and v >= top + (w - u) * low for w, v in points.items()), 'lower bound of D')
    need(any(w < u and v >= top + (w - u) * high for w, v in points.items()), 'upper bound of D')
    need(low < high, 'empty bracket')


def curve_mutations(points, vertices, table):
    out = []

    def m(name, f):
        try:
            f()
        except Reject as e:
            out.append((name, str(e)))
        else:
            raise Reject('mutation accepted: ' + name)
    ulp = Fraction(1, 10 ** 30)
    for known, u, top, low, high in table:
        m('D(%s): lower end raised by 10^-30' % u, lambda: check_bracket(known, u, top, low + ulp, high))
        m('D(%s): upper end lowered by 10^-30' % u, lambda: check_bracket(known, u, top, low, high - ulp))
    worse = dict(points)
    k = vertices[1][0]
    worse[k] -= Fraction(1, 10 ** 30)
    m('envelope: a vertex above its certificate', lambda: check_envelope(worse, vertices))
    m('envelope: one vertex skipped', lambda: check_envelope(points, vertices[:1] + vertices[2:]))
    return out


# ------------------------------------------------------------------------------------------------------------------ driver
JOB = {}


def work(task):
    """one independent piece of the verification; returns plain data, or the reason of a failure"""
    kind = task[0]
    try:
        u = task[1]
        c, claim = JOB['certs'][u], (CLAIMS if u in CLAIMS else OCCUPANCY)[u][2]
        if kind == 'check':
            full = 0
            for s in c['sectors']:
                for b in s:
                    if len(b['L']) <= FULL_LDL:
                        need(ldl_pivots(gram_of(b['L'])), 'negative pivot')
                        full += 1
            check_ward(c, Rules)
            todo, total = patterns(c, Rules)
            return window(c, Rules), full, check_products(todo, Rules), total
        engine = Engine()
        B, info = verify(c, claim, engine)
        out = []
        todo = [z for z in mutations(c, claim) if u == SLOW_RUN or not z[0].startswith(SLOW)]
        for i, (name, d, q, rules) in enumerate(todo):
            if i % task[3] != task[2]:
                continue
            try:
                if rules is not Rules:
                    check_rules(d, rules)
                    engine2 = Engine(rules)
                    verify(d, q, engine2)
                else:
                    verify(d, q, engine)
            except (Reject, ValueError, KeyError, TypeError, IndexError) as e:
                out.append((i, name, '%s' % e if type(e) is Reject else type(e).__name__))
            else:
                out.append((i, name, None))
        need(verify(c, claim, engine)[0] == claim, 'the unmodified certificate must still pass')
        return B, info, out
    except (RuntimeError, ValueError, KeyError, TypeError, IndexError) as e:
        return 'FAILED %s: %s' % (type(e).__name__, e)


def main(argv):
    need(not argv, 'usage: verify_mott_curve.py')
    check_group(Rules)
    check_model(Rules)
    check_moments()
    print('1. D4 closed, convolution identity for A1 A2 B1 B2 E; hopping, density, double occupancy and h_std - h_PH = U/4 per site')
    print('   (n = 1) derived from the CAR for U = %s' % ', '.join(str(u) for u in CLAIMS))
    certs = {}
    for u, (name, sha, claim) in itertools.chain(CLAIMS.items(), OCCUPANCY.items()):
        with open(os.path.join(HERE, name), 'rb') as f:
            blob = f.read()
        need(hashlib.sha256(blob).hexdigest() == sha, name + ': sha256')
        c = certs[u] = parse(gzip.decompress(blob))
        need((c['U'] if u in CLAIMS else (c['dynamics'], c['U'])) == u and c['density'] == DENSITY, name + ': U and density')
        need(u in OCCUPANCY or c['dynamics'] is None, 'the energy bounds must not use stationarity')
        check_rules(c, Rules)
        print('   %-18s %8d bytes  sha256 %s' % (name, len(blob), sha))
    JOB['certs'] = certs
    shards = 1
    order = sorted(certs, key=lambda u: -len(certs[u]['seeds']))        # long tasks first
    tasks = [('mutations', u, k, shards) for u in order for k in range(shards)] + [('check', u) for u in order]
    with multiprocessing.get_context('fork').Pool(WORKERS) as pool:
        result = dict(zip(tasks, pool.map(work, tasks, chunksize=1)))
    for t, r in result.items():
        need(not isinstance(r, str), '%s: %s' % (' '.join(str(z) for z in t), r))
    for u, c in certs.items():
        n, k = len(c['seeds']), len(c['triplets'])
        need(result['check', u][3] == 8 * n * (n + 1) + 4 * k * (k + 1), 'number of products')
    print('2. %d operator products of the %d certificates confirmed by normal ordering, through %d patterns of coinciding sites' % (
        sum(result['check', u][3] for u in certs), len(certs), sum(result['check', u][2] for u in certs)))
    print('3. exact lower bounds')
    points = {Fraction(0): free_energy_lower()}
    killed = 0
    sharp = {}
    for u, c in certs.items():
        B, info, _ = result['mutations', u, 0, shards]
        w, full, _, _ = result['check', u]
        (points if u in CLAIMS else sharp)[u] = B
        rows = sorted(z for k in range(shards) for z in result['mutations', u, k, shards][2])
        need([z[0] for z in rows] == list(range(len(rows))) and len(rows) >= 60, 'mutation list')
        for i, what, why in rows:
            need(why is not None, 'mutation accepted: ' + what)
        killed += len(rows)
        if u in CLAIMS:
            print('   U = %s' % u)
        else:
            print('   ground states at U = %s, objective hopping + V * double occupancy with V = %s' % u)
        print('     %s >= %d / %d' % ('e_std' if u in CLAIMS else 'value', B.numerator, B.denominator))
        print('            = %s...' % dec(B, 15))
        if u in CLAIMS:
            P = B - shift(u)
            print('     e_PH  >= %d / %d = %s...' % (P.numerator, P.denominator, dec(P, 15)))
        print('     %d orbits E(D) c_r, %d spin-triplet orbits; blocks %s' % (len(c['seeds']), len(c['triplets']), ' | '.join(
            ' '.join('%s:%d' % (b['irrep'], len(b['cols'])) for b in s) for s in c['sectors'])))
        print('     all LDL^T pivots positive, %d blocks eliminated again from the Gram matrix; %d Pauli (Ward) rows; %d operator classes; rounding charge %s' % (
            full, sum(1 for z in c['ward'] if z[1] != STATIONARY), info['classes'], dec(info['charge'], 15)))
        if u in OCCUPANCY:
            print('     %d stationarity rows [H, E(D)] confirmed from the CAR' % sum(1 for z in c['ward'] if z[1] == STATIONARY))
        print('     window %d: valid on every periodic L x L torus with L >= %d and on the infinite lattice' % (w, w))
        if u in HAN:
            h = Fraction(HAN[u][0])
            need(B > h, 'above Han')
            print('     above Han K = 7 (%s) by %s' % (HAN[u][0], dec(B - h, 9)))
        if u in AFQMC:
            need(B < Fraction(AFQMC[u][0]), 'below AFQMC')
            print('     below AFQMC (%s) by %s' % (AFQMC[u][0], dec(Fraction(AFQMC[u][0]) - B, 9)))
        print('     mutations: %d of %d rejected' % (len(rows), len(rows)))
    u = SLOW_RUN
    rows = result['mutations', u, 0, shards][2]
    print('4. mutations of the certificate %s (the same list, except entries that rebuild every block, runs for every certificate)' % ((CLAIMS if u in CLAIMS else OCCUPANCY)[u][0]))
    for i, what, why in rows:
        print('   %2d  %-64s %s' % (i + 1, what, why))
    print('5. concave envelope on [0, %s]; e(0) = -16/pi^2 >= %s' % (max(points), down(points[0], 15)))
    vertices = hull(points)
    slopes = check_envelope(points, vertices)
    for (a, la), (b, lb), s in zip(vertices, vertices[1:], slopes):
        print('   %3s <= U <= %-3s   e_std(U) >= %s + %s (U - %s)' % (a, b, down(la), down(s), a))
    print('      U      e_std(U) >=       (U)      e_std(U) >=')
    grid = [envelope(vertices, Fraction(k, 2)) for k in range(25)] if max(points) >= 12 else [Fraction(0)] * 25
    for k in range(0, 13):
        print('   %4s   %s' % (dec(Fraction(k, 2), 1), down(grid[k])) + ('   %4s   %s' % (dec(Fraction(k + 13, 2), 1), down(grid[k + 13])) if k + 13 < 25 else ''))
    for (w, v), x in sharp.items():
        if w == v:
            need(x < Fraction(AFQMC[w][0]), 'below AFQMC')
            print('   with stationarity of the ground state, not used in the envelope: e_std(%s) >= %s' % (w, down(x, 15)))
    print('6. double occupancy')
    table = []
    upper = {}
    for u in map(Fraction, SLATER):
        q, order = SLATER[u]
        upper[u], m = hartree_fock(u, q, order)
        need(upper[u] > points[u], 'the variational energy must lie above the lower bound')
    for label, tops in (('(a) CONDITIONAL on e_std(U) <= E_AFQMC + 2 sigma', {Fraction(u): Fraction(v[0]) + 2 * Fraction(v[1]) for u, v in AFQMC.items()}),
                        ('(b) unconditional, antiferromagnetic Slater determinant as upper bound', upper)):
        print('   ' + label)
        refined = {}
        for u, top in tops.items():
            if any(w > u for w in points):
                low, w1, high, w2 = bracket(points, u, top)
                check_bracket(points, u, top, low, high)
                table.append((points, u, top, low, high))
                print('     U = %-3s E = %s  %s <= D <= %s  width %s  (from U+ = %s, U- = %s)%s' % (
                    u, up(top, 9), down(low, 9), up(high, 9), up(high - low, 6), w1, w2,
                    '  Han K = 7: [%s, %s]' % HAN[u][1:] if u in HAN and label.startswith('(a)') else ''))
            else:
                low, high = Fraction(0), min((top - v) / (u - w) for w, v in points.items() if w < u)
                print('     U = %-3s E = %s  D <= %s' % (u, up(top, 9), up(high, 9)))
            near = dict(points)         # lower bounds valid for the ground states at u
            near.update({v: max(x, points.get(v, x)) for (w, v), x in sharp.items() if w == u})
            if near != points and any(w > u for w in near):
                a, x, b, y = bracket(near, u, top)
                check_bracket(near, u, top, a, b)
                need(a >= low and b <= high, 'stationarity must not loosen the bracket')
                table.append((near, u, top, a, b))
                refined[u] = (a, x, b, y)
            if u in refined:
                a, x, b, y = refined[u]
                print('             with stationarity: %s <= D <= %s  width %s  (V = %s, %s)' % (down(a, 9), up(b, 9), up(b - a, 6), x, y))
                low, high = a, b
            if u in AFQMC and not low < Fraction(AFQMC[u][2]) < high:
                raise Reject('bracket excludes the AFQMC double occupancy')
    extra = curve_mutations(points, vertices, table)
    print('   %d of %d mutations of the envelope and of the brackets rejected' % (len(extra), len(extra)))
    print('PASS: %d certificates, %d mutations rejected, 0 survived' % (len(certs), killed + len(extra)))


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except (RuntimeError, ValueError, KeyError, TypeError, IndexError, OSError) as e:
        print('FAIL: %s: %s' % (type(e).__name__, e))
        sys.exit(1)
