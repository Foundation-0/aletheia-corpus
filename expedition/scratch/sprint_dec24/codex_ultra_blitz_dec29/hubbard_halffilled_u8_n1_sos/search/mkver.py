R=open('[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hubbard_u8_n1_ref/verify_cuprate_ttprime_hubbard.py').read()
def cut(a,b): i=R.index(a);return R[i:R.index(b,i)]
o='''#!/usr/bin/env python3
"""Independent exact verifier: a lower bound for the energy per site of the half-filled Hubbard model on the infinite square lattice.

    h_std = -t sum_<ij>,s (c+_is c_js + h.c.) + U sum_i n_iu n_id                       t = 1, U = 8, density n = 1
    h_PH  = -t sum_<ij>,s (c+_is c_js + h.c.) + U sum_i (n_iu - 1/2)(n_id - 1/2)        = h_std - U n/2 + U/4 = h_std - 2 per site at n = 1

Standard library only, integers and fractions only (no floating point anywhere), nothing imported from the search code.

What is verified.  For a site-pair list D = {(i1,j1),...,(ip,jp)} let
    E(D) = sum_{spins} c+_{i1 s1} .. c+_{ip sp} c_{jp sp} .. c_{j1 s1} .
A certificate consists of operators O = E(D) c_r and spin-triplet operators T_ab = c+_{i a} E(D) c_{j b} (traceless in the spins a, b),
integer lower-triangular matrices L with positive pivots for the three sectors O+ O, O O+, T+ T and the five irreducible
representations of the point group D4, multipliers of linear (Pauli) identities, mu and the scale S.  It is checked, from the
anticommutation relations upwards, that

    S * h_std  =  (sum of squares)  +  sum_w (multiplier)*(operator identity)  +  lam  +  mu * n  +  sum_D r_D E(D)

holds identically after averaging over translations, D4 and the adjoint, so that, because |<E(D)>| <= 2^p,

    e  >=  B  =  (lam + mu - sum_D 2^p |r_D|) / S       in every translation-invariant state with one electron per site.

Neither particle-hole symmetry nor SO(4) is assumed of the state.  All identities live in windows of side w (printed), hence they hold
verbatim on every periodic L x L torus with L >= w, even or odd, and in the infinite lattice.

usage: verify_halffilled_hubbard.py [--file cert.json.gz]
"""
import gzip
import hashlib
import itertools
import json
import multiprocessing
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = 'cert_halffilled_u8.json.gz'
CLAIM = @@CLAIM@@
U = 8
DENSITY = Fraction(1)
SHIFT = Fraction(2)                      # h_std - h_PH per site at n = 1, that is U/2 - U/4
HAN = Fraction(-565, 1000)               # Han, arXiv:2006.06002, Table 2, K = 7 (floating point)
AFQMC = Fraction(-5247, 10000)           # LeBlanc et al., PRX 5, 041041
WORKERS = 4


'''
o+=cut('class Reject(RuntimeError)','def move_seed(g, seed)')
o+='''def move_seed(g, seed):
    """an operator is (D, r) or, for the triplet kind, (D, (i, j)) with sites r, i, j"""
    r = seed[1]
    return (tuple((move(g, i), move(g, j)) for i, j in seed[0]), (move(g, r[0]), move(g, r[1])) if type(r[0]) is tuple else move(g, r))


'''
s=cut('# --------------------------------------------------------------------------- first principles','# ----------------------------------------------------------------------------------------------- calculus')
s=s.replace("""    shells = (((1, 0), (0, 1)), ((1, 1), (1, -1)))     # bonds per site: nearest neighbours (t), diagonal neighbours (t')
    signs = (-1, -1)        # both hopping terms enter the Hamiltonian with a minus sign
    repulsion = 1
""","""    triplet = (4, -2, -1)   # contraction, exchange and trace term of the triplet products
    bonds = ((1, 0), (0, 1))        # bonds per site
    hopping = -1            # the hopping enters the Hamiltonian with a minus sign
    repulsion = 1
""")
o+=s
s=cut('# ----------------------------------------------------------------------------------------------- calculus','def corner(D):')
s=s.replace('"""sum_s O_xs+ O_ys (sec 0) or sum_s O_xs O_ys+ (sec 1) as a list of (coefficient, D)"""\n','''"""sum_s O_xs+ O_ys (sec 0), sum_s O_xs O_ys+ (sec 1) or sum_a T_xa+ T_ya (sec 2) as a list of (coefficient, D)"""
    if sec == 2:
        (D, (i, j)), (F, (k, l)) = x, y
        a, b, c = rules.triplet
        out = [(a, d + ((j, l),)) for d in wick(turn(D), F, rules.depth)] if i == k else []
        out += [(b, d + ((j, l),)) for m in wick(turn(D), ((k, i),), rules.depth) for d in wick(m, F, rules.depth)]
        return out + [(c, d) for d in wick(((j, i),) + turn(D), ((k, l),) + F, rules.depth)]
''')
s=s.replace('''    out = {}
    for s in (0, 1):
        X = expand(x[0], rules, (x[1] + (s,),))''','''    out = {}
    if sec == 2:
        def comp(z, a, b):
            (D, (i, j)) = z
            return poly_mul(poly_mul({((i + (a,),), ()): 1}, expand(D, rules), rules), {((), (j + (b,),)): 1}, rules)
        for f, terms in ((2, ((0, 1, 1),)), (2, ((1, 0, 1),)), (1, ((0, 0, 1), (1, 1, -1)))):
            X, Y = {}, {}
            for a, b, v in terms:
                for m, w in comp(x, a, b).items():
                    add(X, m, v * w)
                for m, w in comp(y, a, b).items():
                    add(Y, m, v * w)
            for m, v in poly_mul(dagger(X, rules), Y, rules).items():
                add(out, m, f * v)
        return out
    for s in (0, 1):
        X = expand(x[0], rules, (x[1] + (s,),))''')
o+=s
o+=cut('def corner(D):','# ------------------------------------------------------------------------------------------------------------- certificate')
o+='''# ------------------------------------------------------------------------------------------------------------- certificate
FIELDS = {'model', 'U', 'density', 'scale', 'mu', 'orbits', 'triplets', 'sectors', 'ward'}


def no_float(s):
    raise Reject('floating-point number in the certificate')


def pairs_of(rows):
    need(all(len(z) == 4 and all(type(w) is int for w in z) for z in rows), 'pair format')
    return tuple(((a, b), (p, q)) for a, b, p, q in rows)


def parse(raw):
    c = json.loads(raw, parse_float=no_float, parse_constant=no_float)
    need(isinstance(c, dict) and set(c) == FIELDS, 'fields')
    seeds = []
    for D, r in c['orbits']:
        need(len(r) == 2 and all(type(z) is int for z in r), 'seed format')
        seeds.append((pairs_of(D), tuple(r)))
    triplets = []
    for D in c['triplets']:
        D = pairs_of(D)
        triplets.append((D[1:], D[0]))
    sectors = [[dict(irrep=b['irrep'], cols=tuple(tuple(z) for z in b['cols']), L=tuple(tuple(int(z, 16) for z in row) for row in b['L']))
                for b in s] for s in c['sectors']]
    ward = []
    for flat, tr, w in c['ward']:
        need(len(flat) % 4 == 0 and all(type(z) is int for z in flat), 'Ward format')
        ward.append((tuple(((flat[i], flat[i + 1]), (flat[i + 2], flat[i + 3])) for i in range(0, len(flat), 4)), tuple(tr), int(w)))
    return dict(U=c['U'], density=Fraction(*c['density']), scale=int(c['scale']), mu=int(c['mu']), seeds=tuple(seeds), triplets=tuple(triplets),
                sectors=sectors, ward=ward)


'''
o+=cut('def ward_terms(D, tr):','def hamiltonian(')
o+='''def hamiltonian(rep, rules):
    """the energy per site as a list of (coefficient, D), written down from the bonds of the model"""
    o = (0, 0)
    out = []
    for b in rules.bonds:
        out += [(Fraction(rules.hopping), ((o, b),)), (Fraction(rules.hopping), ((b, o),))]      # c+_0 c_b + c+_b c_0, summed over the spin
    return out + [(Fraction(rep * rules.repulsion, 2), ((o, o), (o, o)))]              # E(00,00) is twice the double occupancy


'''
s=cut('class Engine:','def check_ward(c, rules)')
s=s.replace("""        need(len(set(seeds)) == len(seeds), 'repeated seed')
        need([len(c['sectors']), sorted(b['irrep'] for s in c['sectors'] for b in s)] == [2, sorted(list(rules.irrep) * 2)], 'two sectors, five irreps each')
""","""        triplets = c['triplets']
        need(len(set(seeds)) == len(seeds) and len(set(triplets)) == len(triplets), 'repeated seed')
        need([len(c['sectors']), sorted(b['irrep'] for s in c['sectors'] for b in s)] == [3, sorted(list(rules.irrep) * 3)], 'three sectors, five irreps each')
""")
s=s.replace("hamiltonian(c['tprime'], c['U'], rules)","hamiltonian(c['U'], rules)")
s=s.replace("self.block(sec, b['irrep'], b['cols'], b['L'], seeds)","self.block(sec, b['irrep'], b['cols'], b['L'], triplets if sec == 2 else seeds)")
s=s.replace("""def check_products(seeds, rules, first=0, step=1):""","""def product_list(seeds, triplets):
    return [(sec, a, d, k) for sec in (0, 1, 2) for a in range(len(triplets if sec == 2 else seeds)) for d in range(a + 1) for k in range(8)]


def window(c, rules):
    \"\"\"side of the smallest square window that contains, up to translation, every product and every linear identity\"\"\"
    w = 1

    def side(sites):
        return 1 + max(max(s[q] for s in sites) - min(s[q] for s in sites) for q in (0, 1))

    def sites(z):
        return [s for p in z[0] for s in p] + (list(z[1]) if type(z[1][0]) is tuple else [z[1]])
    for sec, a, d, k in product_list(c['seeds'], c['triplets']):
        s = c['triplets'] if sec == 2 else c['seeds']
        w = max(w, side(sites(s[a]) + sites(move_seed(rules.group[k], s[d]))))
    for D, tr, m in c['ward']:
        w = max(w, side([s for p in D for s in p]))
    return w


def check_products(seeds, triplets, rules, first=0, step=1):""")
s=s.replace("""    pairs = ((sec, a, d, k) for sec in (0, 1) for a in range(len(seeds)) for d in range(a + 1) for k in range(8))
    for sec, a, d, k in itertools.islice(pairs, first, None, step):
        x, y = seeds[a], move_seed(rules.group[k], seeds[d])
""","""    for sec, a, d, k in product_list(seeds, triplets)[first::step]:
        s = triplets if sec == 2 else seeds
        x, y = s[a], move_seed(rules.group[k], s[d])
""")
o+=s
o+=cut('def check_ward(c, rules)','def check_model(rules)')
o+='''def check_model(rules):
    """the symmetries used to merge moments are symmetries of the Hamiltonian and of the class of operators"""
    o = (0, 0)
    need(all(x * x + y * y == 1 for x, y in rules.bonds), 'bond length')
    bonds = {frozenset((o, b)) for x, y in rules.bonds for b in ((x, y), (-x, -y))}
    need(len(bonds) == 4, 'every site has four neighbours')
    for g in rules.group:
        need({frozenset(move(g, s) for s in b) for b in bonds} == bonds, 'the bonds are not invariant')
    need(rules.hopping == -1 and rules.repulsion == 1, 'sign convention of the Hamiltonian')
    for D in (((o, o),), ((o, (1, 0)),), ((o, o), (o, o)), ((o, (1, 1)), ((1, 0), (0, 1)))):
        P = expand(D, rules)
        flip = {}
        for (cr, an), v in P.items():
            a, s = sort_sign(tuple((x, y, 1 - q) for x, y, q in cr), rules.sign)
            b, t = sort_sign(tuple((x, y, 1 - q) for x, y, q in an), rules.sign)
            add(flip, (a, b), v * s * t)
        need(flip == P, 'E(D) is not invariant under spin flip')
        need(dagger(P, rules) == expand(turn(D), rules), 'adjoint')
        need(expand(D[::-1], rules) == P, 'order of the pairs')
    # E(ij) is the hopping operator, E(ii) the density and E(ii,ii) twice the double occupancy
    up, dn = o + (0,), o + (1,)
    density = expand(((o, o),), rules)
    need(density == {((up,), (up,)): 1, ((dn,), (dn,)): 1}, 'density')
    need(expand(((o, (1, 0)),), rules) == {((o + (s,),), ((1, 0, s),)): 1 for s in (0, 1)}, 'hopping')
    docc = poly_mul({((up,), (up,)): 1}, {((dn,), (dn,)): 1}, rules)
    need(expand(((o, o), (o, o)), rules) == {m: 2 * v for m, v in docc.items()}, 'double occupancy')
    # U (n_up - 1/2)(n_dn - 1/2) = U n_up n_dn - (U/2)(n_up + n_dn) + U/4 as operators, hence the shift at density one
    half = Fraction(1, 2)
    shifted = poly_mul({((up,), (up,)): Fraction(1), ((), ()): -half}, {((dn,), (dn,)): Fraction(1), ((), ()): -half}, rules)
    rhs = {m: Fraction(v) for m, v in docc.items()}
    for m, v in density.items():
        add(rhs, m, -half * v)
    add(rhs, ((), ()), half * half)
    need(shifted == rhs and U * half * DENSITY - U * half * half == SHIFT, 'shift between the two conventions')


'''
o+=cut('def verify(c, claim, engine):','def mutations(c, claim):')
o+='''def mutations(c, claim):
    """list of (name, certificate, claim, rules); every one of them must be rejected"""
    out = []

    def m(name, d=c, q=claim, rules=Rules):
        out.append((name, d, q, rules))
    m('claim: B + 10^-6', q=claim + Fraction(1, 10 ** 6))
    m('claim: B + 10^-12', q=claim + Fraction(1, 10 ** 12))
    m('claim: B + one unit of the numerator', q=claim + Fraction(1, claim.denominator))
    m('claim: B with the sign lost', q=-claim)
    m('convention: B + 2 claimed for h_std (U/4 with the wrong sign)', q=claim + 2)
    m('convention: shift U/2 instead of U/4', q=claim - 2)
    m('model: + t instead of - t', rules=with_rules(hopping=1))
    m('model: attractive U', rules=with_rules(repulsion=-1))
    m('model: one bond direction dropped', rules=with_rules(bonds=((1, 0),)))
    m('model: diagonal bonds', rules=with_rules(bonds=((1, 1), (1, -1))))
    m('data: U = 6', alter(c, U=6))
    m('data: U = 10', alter(c, U=10))
    m('data: density 7/8', alter(c, density=Fraction(7, 8)))
    m('data: density 9/8', alter(c, density=Fraction(9, 8)))
    m('data: mu + 1 (last unit) at density 7/8', alter(c, mu=c['mu'] + 1, density=Fraction(7, 8)))
    m('data: sign of mu', alter(c, mu=-c['mu']))
    m('data: scale halved', alter(c, scale=c['scale'] // 2))
    m('data: scale doubled', alter(c, scale=c['scale'] * 2))
    for sec in (0, 1, 2):
        for b in range(5):
            i, j = largest(c['sectors'][sec][b]['L'])
            m('sector %d block %s: sign of L[%d][%d]' % (sec, c['sectors'][sec][b]['irrep'], i, j), alter_L(c, sec, b, i, j, int.__neg__))
    L = c['sectors'][0][0]['L']
    m('L: last unit of one entry', alter_L(c, 0, 0, 5, 2, lambda v: v + 1))
    m('L: last unit of one pivot', alter_L(c, 0, 0, 5, 5, lambda v: v + 1))
    m('L: last unit of one triplet entry', alter_L(c, 2, 0, 5, 2, lambda v: v + 1))
    m('L: negative pivot', alter_L(c, 1, 2, 7, 7, int.__neg__))
    m('L: negative triplet pivot', alter_L(c, 2, 0, 4, 4, int.__neg__))
    m('L: zero pivot', alter_L(c, 0, 4, 3, 3, lambda v: 0))
    m('L: one row removed', alter_block(c, 0, 0, L=L[:-1]))
    m('L: one row too short', alter_block(c, 0, 0, L=L[:-1] + (L[-1][1:],)))
    k = c['sectors'][0][0]['cols']
    m('blocks: one column relabelled', alter_block(c, 0, 0, cols=(k[1],) + k[1:]))
    m('blocks: two columns exchanged', alter_block(c, 0, 0, cols=(k[1], k[0]) + k[2:]))
    k = c['sectors'][0][4]['cols']
    m('blocks: group label of an E column', alter_block(c, 0, 4, cols=((k[0][0], 2),) + k[1:]))
    s0, s1, s2 = c['sectors']
    m('blocks: the sectors O+O and OO+ exchanged', alter(c, sectors=[s1, s0, s2]))
    names = [b['irrep'] for b in s0]
    x, y = names.index('B1'), names.index('B2')
    m('blocks: labels B1 and B2 exchanged', alter_block(alter_block(c, 0, x, irrep='B2'), 0, y, irrep='B1'))
    m('blocks: one block dropped', alter(c, sectors=[s0[1:], s1, s2]))
    m('blocks: triplet sector dropped', alter(c, sectors=[s0, s1]))
    big = max(range(len(c['ward'])), key=lambda q: abs(c['ward'][q][2]))
    D, tr, w = c['ward'][big]
    m('Ward: sign of the largest multiplier', alter_ward(c, big, (D, tr, -w)))
    m('Ward: multiplier + 1', alter_ward(c, big, (D, tr, w + 1)))
    m('Ward: one identity dropped', alter_ward(c, big, None))
    m('Ward: all identities dropped', alter(c, ward=[]))
    m('Ward: one site moved', alter_ward(c, big, (((D[0][0], (D[0][1][0] + 1, D[0][1][1])),) + D[1:], tr, w)))
    m('Ward: repeated index in the triple', alter_ward(c, big, (D, (tr[0], tr[1], tr[1]), w)))
    m('Ward: index out of range', alter_ward(c, big, (D, (tr[0], tr[1], len(D)), w)))
    m('orbits: last one dropped', alter(c, seeds=c['seeds'][:-1]))
    m('orbits: one duplicated over another', alter(c, seeds=c['seeds'][:-1] + c['seeds'][:1]))
    k = next(i for i, (D, r) in enumerate(c['seeds']) if len(D) == 1 and turn(D) != D)
    m('orbits: annihilator of one seed moved', alter_seed(c, k, lambda D, r: (D, (r[0] + 1, r[1]))))
    m('orbits: the pair of one seed reversed', alter_seed(c, k, lambda D, r: (turn(D), r)))
    m('orbits: two seeds exchanged', alter(c, seeds=(c['seeds'][1], c['seeds'][0]) + c['seeds'][2:]))
    t = c['triplets']
    m('triplets: two seeds exchanged', alter(c, triplets=(t[1], t[0]) + t[2:]))
    k = next(i for i, (D, (a, b)) in enumerate(t) if D and D[0][0] != a)
    m('triplets: the spin matrix on another pair', alter(c, triplets=t[:k] + (((t[k][1],) + t[k][0][1:], t[k][0][0]),) + t[k + 1:]))
    m('CAR: operators commute instead of anticommuting', rules=with_rules(sign=1))
    m('CAR: {c, c+} = 0', rules=with_rules(contraction=0))
    m('CAR: {c, c+} = 2', rules=with_rules(contraction=2))
    m('CAR: {c, c+} = -1', rules=with_rules(contraction=-1))
    m('spin: one species only', rules=with_rules(spins=(0,)))
    m('spin: relative sign between the species', rules=with_rules(weight=(1, -1)))
    m('spin: anticommutator summed over one species', rules=with_rules(double=1))
    m('product: sign of the exchange term', rules=with_rules(exchange=1))
    m('product: triplet replaced by all spin components', rules=with_rules(triplet=(4, -2, 0)))
    m('product: sign of the triplet exchange term', rules=with_rules(triplet=(4, 2, -1)))
    m('product: triplet contraction term halved', rules=with_rules(triplet=(2, -2, -1)))
    m('product: no contractions', rules=with_rules(depth=0))
    m('product: at most one contraction', rules=with_rules(depth=1))
    G = NUMBERING
    m('group: one element repeated', rules=with_rules(group=G[:7] + G[:1]))
    m('group: a shear instead of a reflection', rules=with_rules(group=G[:7] + ((1, 1, 0, 1),)))
    m('group: two elements exchanged in the numbering', rules=with_rules(group=(G[0], G[2], G[1]) + G[3:]))
    bad = dict(IRREP)
    bad['B1'] = (lambda g: diag(g) if g != G[1] else 1, 1)
    m('irreps: one wrong character of B1', rules=with_rules(irrep=bad))
    bad = dict(IRREP)
    bad['E'] = (lambda g: 2 * g[0], 2)
    m('irreps: E not normalised', rules=with_rules(irrep=bad))
    return out


def everything(c, claim, rules, engine, step):
    check_group(rules)
    check_model(rules)
    if step:
        check_products(c['seeds'], c['triplets'], rules, 0, step)
        check_ward(c, rules)
    return verify(c, claim, engine)


'''
o+=cut('# --------------------------------------------------------------------------------- exact diagonalisation','def grid_bonds(')
o+='''def grid_bonds(w, h):
    """open w x h cluster"""
    return {(y * w + x, (y + dy) * w + x + dx): 1 for y in range(h) for x in range(w) for dx, dy in ((1, 0), (0, 1)) if x + dx < w and y + dy < h}


def clusters(which):
    """half-filled clusters.  Open clusters tile the plane, so their energies per site are rigorous upper bounds for the infinite
    lattice.  The periodic 2x2 torus (every bond doubled) lies below the window size and is reported for the convention only."""
    if which == 0:
        P = grid_bonds(2, 2)
        a = ground_bracket(cluster(4, P, 2, 2, U), -20, Fraction(-1, 7), 40)
        b = ground_bracket(cluster(4, {k: 2 for k in P}, 2, 2, U), -20, Fraction(-1, 7), 40)
        return [x / 4 for x in a + b]
    r, var = rayleigh(cluster(8, grid_bonds(4, 2), 4, 4, U), 40, -1, 90)
    return [r / 8, var]


# ------------------------------------------------------------------------------------------------------------------ driver
JOB = {}


def work(task):
    """one independent piece of the verification; returns plain data, or the reason of a failure"""
    kind = task[0]
    c = JOB['cert']
    try:
        if kind == 'products':
            return check_products(c['seeds'], c['triplets'], Rules, task[1], task[2])
        if kind == 'clusters':
            return clusters(task[1])
        if kind == 'bound':
            check_ward(c, Rules)
            return verify(c, CLAIM, Engine()) + (window(c, Rules),)
        if kind == 'mutations':
            engine = Engine()
            out = []
            for i, (name, d, q, rules) in enumerate(mutations(c, CLAIM)):
                if i % task[2] == task[1]:
                    own = rules is not Rules
                    try:
                        everything(d, q, rules, Engine(rules) if own else engine, 101 if own else 0)
                    except Reject as e:
                        out.append((i, name, str(e)))
                    else:
                        out.append((i, name, None))
            need(verify(c, CLAIM, engine)[0] == CLAIM, 'the unmodified certificate must still pass')
            return out
        raise RuntimeError('unknown task')
    except (RuntimeError, ValueError, KeyError, TypeError, IndexError) as e:
        return 'FAILED %s: %s' % (type(e).__name__, e)


def main(argv):
    path = os.path.join(HERE, CERT)
    if argv:
        need(len(argv) == 2 and argv[0] == '--file', 'usage: verify_halffilled_hubbard.py [--file cert.json.gz]')
        path = argv[1]
    check_group(Rules)
    print('1. D4 has 8 elements, is closed; the convolution identity holds for A1 A2 B1 B2 E')
    check_model(Rules)
    print('2. nearest-neighbour bonds are invariant; hopping, density, double occupancy and h_std - h_PH = %s per site (n = 1) from the CAR' % SHIFT)
    with open(path, 'rb') as f:
        blob = f.read()
    c = parse(gzip.decompress(blob))
    need(c['U'] == U and c['density'] == DENSITY, 'U = 8 and density 1 expected')
    print('   %s  %d bytes  sha256 %s' % (os.path.basename(path), len(blob), hashlib.sha256(blob).hexdigest()))
    JOB['cert'] = c
    pieces, shards = 8, 6
    tasks = [('bound',), ('clusters', 1)] + [('mutations', k, shards) for k in range(shards)] + [('products', k, pieces) for k in range(pieces)] + [('clusters', 0)]
    with multiprocessing.get_context('fork').Pool(WORKERS) as pool:
        result = dict(zip(tasks, pool.map(work, tasks, chunksize=1)))
    for t, r in result.items():
        need(not isinstance(r, str), '%s: %s' % (' '.join(str(z) for z in t), r))
    n, k = len(c['seeds']), len(c['triplets'])
    count = sum(result['products', i, pieces] for i in range(pieces))
    need(count == 8 * n * (n + 1) + 4 * k * (k + 1), 'number of products')
    print('3. %d orbits E(D) c_r and %d spin-triplet orbits; %d operator products confirmed by normal ordering' % (n, k, count))
    B, info, w = result['bound',]
    print('4. exact bound')
    for name, s in zip(('O+ O', 'O O+', 'T+ T'), c['sectors']):
        print('   %s blocks %s' % (name, ' '.join('%s:%d' % (b['irrep'], len(b['cols'])) for b in s)))
    print('   %d blocks, all pivots positive integers; %d Pauli identities confirmed; operator classes %d, %d with rounding residual, charge %s; mu = %s' % (
        info['blocks'], len(c['ward']), info['classes'], info['nonzero'], dec(info['charge'], 18), dec(info['mu'])))
    print('   every identity fits into a window of side %d: valid on every periodic L x L torus with L >= %d and on the infinite lattice' % (w, w))
    print('   h_std: e >= %d / %d' % (B.numerator, B.denominator))
    print('            = %s...' % dec(B, 18))
    P = B - SHIFT
    print('   h_PH : e >= %d / %d' % (P.numerator, P.denominator))
    print('            = %s...' % dec(P, 18))
    print('   above Han K=7 (-0.565, floating point) by %s;  below AFQMC (-0.5247) by %s' % (dec(B - HAN), dec(AFQMC - B)))
    need(HAN < B < AFQMC, 'the bound must lie between the published lower bound and the published estimate')
    print('5. mutations')
    rows = sorted(z for i in range(shards) for z in result['mutations', i, shards])
    need([z[0] for z in rows] == list(range(len(rows))) and len(rows) >= 60, 'mutation list')
    for i, what, why in rows:
        need(why is not None, 'mutation accepted: ' + what)
        print('   %2d  %-60s rejected: %s' % (i + 1, what, why))
    print('   %d of %d mutations rejected' % (len(rows), len(rows)))
    print('6. half-filled clusters (exact integer matrices)')
    a, b, p, q = result['clusters', 0]
    r, var = result['clusters', 1]
    print('   open 2x2 : E0/4 in (%s, %s)   e_std <= %s   e_PH <= %s' % (dec(a), dec(b), dec(b), dec(b - SHIFT)))
    print('   open 4x2 : Rayleigh quotient/8 = %s (variance %s)   e_std <= %s   e_PH <= %s' % (dec(r), dec(var), dec(r), dec(r - SHIFT)))
    print('   periodic 2x2 (doubled bonds, L = 2 < %d, outside the theorem): E0/4 in (%s, %s)' % (w, dec(p), dec(q)))
    need(B < r < b, 'the lower bound exceeds a rigorous upper bound')
    print('   %s <= e_std <= %s' % (dec(B), dec(r)))
    print('PASS: e(U=8, n=1) >= %d/%d (h_std), %d mutations rejected' % (B.numerator, B.denominator, len(rows)))


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except (RuntimeError, ValueError, KeyError, TypeError, IndexError, OSError) as e:
        print('FAIL: %s: %s' % (type(e).__name__, e))
        sys.exit(1)
'''
import sys
o=o.replace('@@CLAIM@@',sys.argv[2]);open(sys.argv[1],'w').write(o)
