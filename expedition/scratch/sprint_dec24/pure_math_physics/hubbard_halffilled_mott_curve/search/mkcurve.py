"""assemble verify_mott_curve.py: rule engine text from the reviewed U = 8 verifier plus the curve part (search side)"""
import re,sys,json,gzip,hashlib
R=open('[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hubbard_mott_ref/verify_halffilled_hubbard.py').read()
def sub(a,b,n=1):
    global R
    if R.count(a)!=n: raise SystemExit('pattern %r occurs %d times'%(a,R.count(a)))
    R=R.replace(a,b)
i=R.index('class Reject(');j=R.index('# --------------------------------------------------------------------------------------------------------- mutation tests')
R=R[i:j]
sub("return out + [(Fraction(rep * rules.repulsion, 2), ((o, o), (o, o)))]","return out + [(rep * rules.repulsion / 2, ((o, o), (o, o)))]")
sub("return dict(U=c['U'],","u = c['U']\n    need(type(u) is int or (type(u) is list and len(u) == 2 and all(type(z) is int for z in u)), 'U format')\n    return dict(U=Fraction(u) if type(u) is int else Fraction(*u),")
# Gram matrices: allow an explicit matrix, checked by elimination
sub("""        key = (sec, irrep, cols, L, seeds)
        r = self.blocks.get(key)""","""        key = (sec, irrep, cols, L, seeds, gram)
        r = self.blocks.get(key)""")
sub("def block(self, sec, irrep, cols, L, seeds):","def block(self, sec, irrep, cols, L, seeds, gram=None):")
sub("""        f = rules.irrep[irrep][0]
        # sum_k""","""        if gram is not None:
            need(len(gram) == len(L) and ldl_pivots(gram), 'Gram matrix is not positive definite')
        f = rules.irrep[irrep][0]
        # sum_k""")
sub("v = sum(map(int.__mul__, L[i], L[j])) * (1 if i == j else 2)","v = (sum(map(int.__mul__, L[i], L[j])) if gram is None else gram[i][j]) * (1 if i == j else 2)")
sub("triplets if sec == 2 else seeds).items():\n                    r[D]","triplets if sec == 2 else seeds, b.get('gram')).items():\n                    r[D]")
sub("class Engine:",'''def ldl_pivots(G):
    """exact rational LDL^T elimination of a symmetric matrix: True if and only if every pivot is positive"""
    n = len(G)
    M = [[Fraction(v) for v in row] for row in G]
    need(all(len(row) == n for row in G) and all(G[i][j] == G[j][i] for i in range(n) for j in range(i)), 'Gram matrix must be symmetric')
    for k in range(n):
        p = M[k][k]
        if p <= 0:
            return False
        for i in range(k + 1, n):
            f = M[i][k] / p
            if f:
                for j in range(k + 1, i + 1):
                    M[i][j] -= f * M[j][k]
    return True


def gram_of(L):
    n = len(L)
    G = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            G[i][j] = G[j][i] = sum(map(int.__mul__, L[i], L[j]))
    return tuple(map(tuple, G))


class Engine:''')
# model check at every U
sub("need(shifted == rhs and U * half * DENSITY - U * half * half == SHIFT, 'shift between the two conventions')",
"need(shifted == rhs, 'shift between the two conventions')\n    for u in CLAIMS:\n        need(u * half * DENSITY - u * half * half == u / 4 == shift(u), 'the shift at density one is U/4')")
# product check without duplicates across certificates
a=R.index("def check_products(");b=R.index("def check_ward(")
R=R[:a]+'''def patterns(c, rules):
    """the operator products of a certificate up to an injective relabelling of the sites.  A relabelling is an automorphism of the
    CAR algebra and both sides of the product rule only ask whether two sites are equal, so one product per pattern suffices"""
    def label(z, names):
        def one(s):
            return (names.setdefault(s, len(names)), 0)
        D = tuple((one(i), one(j)) for i, j in z[0])
        return (D, (one(z[1][0]), one(z[1][1]))) if type(z[1][0]) is tuple else (D, one(z[1]))
    seen = set()
    total = 0
    for sec in (0, 2):
        s = c['triplets'] if sec == 2 else c['seeds']
        images = [[move_seed(g, z) for g in rules.group] for z in s]
        for a, x in enumerate(s):
            for d in range(a + 1):
                for y in images[d]:
                    names = {}
                    seen.add((sec, label(x, names), label(y, names)))
                    total += 1 if sec == 2 else 2
    seen |= {(1, x, y) for sec, x, y in seen if sec == 0}
    return sorted(seen, key=repr), total


def check_products(products, rules):
    """every operator product in the list, from the anticommutation relations; returns the number of products compared"""
    count = 0
    memo = {}
    for sec, x, y in products:
        rhs = {}
        for v, D in product(sec, x, y, rules):
            e = memo.get(D)
            if e is None:
                e = memo[D] = expand(D, rules)
            for m, z in e.items():
                add(rhs, m, v * z)
        need(product_from_car(sec, x, y, rules) == rhs, 'product rule disagrees with the anticommutation relations')
        count += 1
    return count


'''+R[b:]
# stationarity rows <[H, E(D)]> = 0 for the ground states at the coupling `dynamics`
sub("need(isinstance(c, dict) and set(c) == FIELDS, 'fields')","need(isinstance(c, dict) and set(c) - {'dynamics'} == FIELDS, 'fields')")
sub("return dict(U=Fraction(u) if type(u) is int else Fraction(*u),","return dict(dynamics=Fraction(*c['dynamics']) if 'dynamics' in c else None, U=Fraction(u) if type(u) is int else Fraction(*u),")
sub("""        for D, tr, w in c['ward']:
            need(len(tr) == 3""","""        for D, tr, w in c['ward']:
            if tr == STATIONARY:
                need(c['dynamics'] is not None, 'stationarity row without a coupling')
                for F, v in commutator(D, c['dynamics'], rules).items():
                    k = self.cls(F)
                    need((v * w).denominator == 1, 'integral row')
                    r[k] = r.get(k, 0) - int(v * w)
                continue
            need(len(tr) == 3""")
sub("""    for D, tr, w in c['ward']:
        tot = {}
        for F in""","""    for D, tr, w in c['ward']:
        if tr == STATIONARY:
            check_commutator(D, c['dynamics'], rules)
            continue
        tot = {}
        for F in""")
sub("class Classes:",'''STATIONARY = (-2, -2, -2)


def local_terms(D, u, rules):
    """the terms of H = sum over ordered neighbours of hopping * E(x,y) + (u/2) sum_x E(xx,xx) that touch a site of D"""
    sites = sorted({s for p in D for s in p})
    steps = [b for x, y in rules.bonds for b in ((x, y), (-x, -y))]
    out = {((x, x), (x, x)): u * rules.repulsion / 2 for x in sites}
    for x in sites:
        for b in steps:
            y = (x[0] + b[0], x[1] + b[1])
            out[(x, y),] = out[(y, x),] = Fraction(rules.hopping)
    return out


def commutator(D, u, rules):
    """[H, E(D)] as a combination of strings"""
    out = {}
    for h, v in local_terms(D, u, rules).items():
        for F in wick(h, D, rules.depth):
            add(out, tuple(sorted(F)), v)
        for F in wick(D, h, rules.depth):
            add(out, tuple(sorted(F)), -v)
    return out


def check_commutator(D, u, rules):
    """the same commutator from the anticommutation relations, with every term of H that touches a site of D"""
    P, lhs, rhs = expand(D, rules), {}, {}
    for h, v in local_terms(D, u, rules).items():
        H = expand(h, rules)
        for m, z in poly_mul(H, P, rules).items():
            add(lhs, m, v * z)
        for m, z in poly_mul(P, H, rules).items():
            add(lhs, m, -v * z)
    for F, v in commutator(D, u, rules).items():
        for m, z in expand(F, rules).items():
            add(rhs, m, v * z)
    need(lhs == rhs, 'commutator')


class Classes:''')
a=R.index("def verify(c, claim, engine):")
R=R[:a].rstrip()+'\n\n\n'
R=R.replace("class Reject(RuntimeError):","class Reject(ValueError):")
a='tuple(j + (q,) for (i, j), q in zip(D[::-1], sp[::-1]))'
if R.count(a)!=1: raise SystemExit('expand')
R=R.replace(a,'tuple(j + (q ^ rules.flip,) for (i, j), q in zip(D[::-1], sp[::-1]))')
sub("    double = 2 ","    flip = 0                # 1 would pair every creator with an annihilator of the opposite spin\n    double = 2 ")
V=open('[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hubbard_mott_ref/verify_halffilled_hubbard.py').read()
def cut(a,b): i=V.index(a);return V[i:V.index(b,i)]
MU=cut('# --------------------------------------------------------------------------------------------------------- mutation tests\n','def everything(')
def ms(a,b):
    global MU
    if MU.count(a)!=1: raise SystemExit('mutation %r'%a)
    MU=MU.replace(a,b)
ms("def mutations(c, claim):","def mutations(c, claim):")
ms("    m('convention: B + 2 claimed for h_std (U/4 with the wrong sign)', q=claim + 2)\n    m('convention: shift U/2 instead of U/4', q=claim - 2)\n",
"""    m('convention: shift applied with the wrong sign (B - U/2)', q=claim - 2 * shift(c['U']))
    m('convention: shift U/2 instead of U/4', q=claim + shift(c['U']))
    m('convention: shift forgotten (h_PH value claimed for h_std)', q=claim - shift(c['U']))
""")
ms("m('data: U = 6', alter(c, U=6))","m('data: U + 1', alter(c, U=c['U'] + 1))")
ms("m('data: U = 10', alter(c, U=10))","m('data: U - 1', alter(c, U=c['U'] - 1))\n    m('data: sign of U', alter(c, U=-c['U']))")
ms("    L = c['sectors'][0][0]['L']\n","""    small = min(range(5), key=lambda b: len(c['sectors'][2][b]['L']))
    G = gram_of(c['sectors'][2][small]['L'])
    big = 2 * G[0][0]
    m('Gram: rank-one term subtracted, matrix becomes indefinite', alter_block(c, 2, small, gram=((G[0][0] - big,) + G[0][1:],) + G[1:]))
    m('Gram: rank-one term of one unit subtracted, matrix stays positive', alter_block(c, 2, small, gram=((G[0][0] - 1,) + G[0][1:],) + G[1:]))
    m('Gram: not symmetric', alter_block(c, 2, small, gram=((G[0][0], G[0][1] + 1) + G[0][2:],) + G[1:]))
    L = c['sectors'][0][0]['L']
""")
ms("    big = max(range(len(c['ward'])), key=lambda q: abs(c['ward'][q][2]))\n","    pauli = [q for q in range(len(c['ward'])) if c['ward'][q][1] != STATIONARY]\n    big = max(pauli, key=lambda q: abs(c['ward'][q][2]))\n")
ms("    m('Ward: all identities dropped', alter(c, ward=[]))\n","""    m('Ward: all identities dropped', alter(c, ward=[]))
    if c['dynamics'] is not None:
        q = max((q for q in range(len(c['ward'])) if c['ward'][q][1] == STATIONARY), key=lambda q: abs(c['ward'][q][2]))
        F, t, v = c['ward'][q]
        m('stationarity: coupling of the commutators changed', alter(c, dynamics=c['dynamics'] + 2))
        m('stationarity: coupling missing', alter(c, dynamics=None))
        m('stationarity: sign of the largest multiplier', alter_ward(c, q, (F, t, -v)))
        m('stationarity: one row dropped', alter_ward(c, q, None))
        m('stationarity: all rows dropped', alter(c, ward=[z for z in c['ward'] if z[1] != STATIONARY]))
""")
ms("    m('spin: one species only'","    m('spin: annihilator spin index swapped', rules=with_rules(flip=1))\n    m('spin: one species only'")
ALL_=json.load(open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve/search/claims.json'))
CLAIMS=[c for c in ALL_ if 'dyn' not in c];OCC=[c for c in ALL_ if 'dyn' in c]
HEAD='''#!/usr/bin/env python3
"""Exact lower bounds for the ground-state energy per site of the half-filled Hubbard model on the infinite square lattice, for a
list of couplings, the concave lower envelope for every U in between, and brackets for the double occupancy.

    h_std(U) = - sum_<xy>,s (c+_xs c_ys + h.c.) + U sum_x n_xu n_xd               t = 1, density n = 1
    h_PH(U)  = - sum_<xy>,s (c+_xs c_ys + h.c.) + U sum_x (n_xu - 1/2)(n_xd - 1/2) = h_std(U) - U/4 per site at n = 1

Standard library only, integers and fractions only (no floating point anywhere), nothing imported from the search code.

1. Certificates.  For a site-pair list D = {(i1,j1),...,(ip,jp)} let
       E(D) = sum_{spins} c+_{i1 s1} .. c+_{ip sp} c_{jp sp} .. c_{j1 s1} .
   A certificate holds operators O = E(D) c_r and spin-triplet operators T_ab = c+_{i a} E(D) c_{j b} (traceless in a, b), integer
   lower-triangular L with positive pivots for the sectors O+ O, O O+, T+ T and the five irreps of D4, multipliers of linear (Pauli)
   identities, mu and the scale S.  The Gram matrix of a block is G = L L^T, i.e. G = M diag(L_jj^2) M^T with M = L diag(1/L_jj) unit
   lower triangular: an exact rational LDL^T factorisation whose pivots L_jj^2 are all positive.  Blocks up to order FULL_LDL are
   also eliminated from G by themselves.  It is checked, from the anticommutation relations upwards, that
       S h_std = (sum of squares) + sum_w (multiplier)(operator identity) + lam + mu n + sum_D r_D E(D)
   holds after averaging over translations, D4 and the adjoint; since |<E(D)>| <= 2^p,
       e_std(U) >= L(U) = (lam + mu - sum_D 2^p |r_D|) / S    in every translation-invariant state with one electron per site.
   e_std(U) is the infimum over those states; convexity of the state space lets one average over D4, spin flip and (Cesaro) translations.

2. U = 0.  Both spins fill the negative part of the band, e(0) = - average |2 cos a + 2 cos b| = -4 average |cos u| |cos v| = -16/pi^2
   (u, v = (a +- b)/2).  A lower bound of pi from Machin's formula gives a rational lower bound of e(0).

3. Envelope.  e_std(U) = inf (hopping energy + U double occupancy) is an infimum of affine functions of U, hence concave: the chord
   between two certified points is a lower bound in between.

4. Double occupancy.  With e(U) <= E(U) and any two couplings U- < U < U+ with lower bounds L,
       (L(U+) - E(U)) / (U+ - U)  <=  D  <=  (E(U) - L(U-)) / (U - U-)
   for the double occupancy D of every ground state at U.  It follows from concavity, or directly: the ground state at U is a trial
   state at U+-, so L(U+-) <= e(U) + (U+- - U) D.
   Sharper: a ground state at U is stationary, <[H_U, X]> = 0 for every local X.  A certificate for h_std(V) that also uses rows
   (multiplier) [H_U, E(D)] proves <hopping> + V D >= L(U; V) for the ground states at U only, and L(U; V) replaces L(V) above.
   Why stationary: averaging a state with its particle-hole image keeps the h_PH energy and gives density one, so a minimiser at
   n = 1 minimises h_PH over all densities; translation-invariant minimisers are ground states of the infinite system and hence
   invariant under its dynamics (Bratteli, Kishimoto, Robinson 1978); E(D) conserves the particle number, so mu drops out.
   E is either
     (a) the published AFQMC energy plus two standard errors: this bracket is CONDITIONAL on e(U) <= E_AFQMC + 2 sigma, or
     (b) the energy of an antiferromagnetic Slater determinant on the infinite lattice: unconditional (see hartree_fock).

usage: verify_mott_curve.py
"""
import gzip
import hashlib
import itertools
import json
import math
import multiprocessing
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
DENSITY = Fraction(1)
WORKERS = 4
FULL_LDL = 40
# U: (certificate, sha256, lower bound of e_std claimed)
CLAIMS = {
%s}
# (U, V): the same for the lower bound of (hopping energy + V * double occupancy) in all ground states at the coupling U
OCCUPANCY = {
%s}
# U: E(K = 7) of Table 2 and D(K = 7) bounds of Table 3 in Han, arXiv:2006.06002 (floating-point semidefinite programs)
HAN = {2: ('-1.221', '0.160', '0.224'), 4: ('-0.913', '0.106', '0.169'), 6: ('-0.705', '0.071', '0.117'), 8: ('-0.565', '0.049', '0.079')}
# U: energy, standard error, double occupancy; AFQMC, LeBlanc et al., PRX 5, 041041
AFQMC = {2: ('-1.1763', '0.0002', '0.1923'), 4: ('-0.8603', '0.0002', '0.1262'), 6: ('-0.6568', '0.0003', '0.0810'),
         8: ('-0.5247', '0.0002', '0.0540'), 12: ('-0.3693', '0.0002', '0.0278')}
# U: (q, order) of the Slater determinant with staggered field (8/q - q)/2; the order of the Taylor polynomial must be odd
SLATER = {2: (Fraction(2478, 1000), 401), 4: (Fraction(1767, 1000), 101), 6: (Fraction(1280, 1000), 101), 8: (Fraction(986, 1000), 101),
          12: (Fraction(664, 1000), 61)}


def shift(u):
    """h_std - h_PH per site at density one"""
    return u / 4


'''%(''.join('    Fraction(%s): (%r, %r,\n        Fraction(%s, %s)),\n'%(c['U'].replace('/',', '),c['file'],c['sha'],c['num'],c['den']) for c in CLAIMS),''.join('    (Fraction(%s), Fraction(%s)): (%r, %r,\n        Fraction(%s, %s)),\n'%(c['dyn'].replace('/',', '),c['U'].replace('/',', '),c['file'],c['sha'],c['num'],c['den']) for c in OCC))
TAIL=open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve/search/curve_tail.py').read()
open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve/verify_mott_curve.py','w').write(HEAD+R+MU+TAIL)
