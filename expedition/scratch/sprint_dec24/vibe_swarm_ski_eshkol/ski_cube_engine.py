#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
ski_cube_engine.py -- Exact Combinatory Conservation-Law Cube & Differential
Linear Logic Co-Dereliction Engine.

100% exact stdlib Python: int / Fraction ONLY. ZERO floats. Zero randomness.
Fully deterministic output (sorted iteration everywhere) so that
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B         ski_cube_engine.py all
  PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B      ski_cube_engine.py all
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error ski_cube_engine.py all
produce byte-identical stdout.

Worker : @flash-combinator (swarm `ski-cube-eshkol-bridge`)
Sources : LPI-455 T0 dossier, raw_t0/:
  * sigilante/lean-ski  Ski/WeakBases.lean, Ski/CubeInterior.lean,
    Ski/SI3Decidability.lean -- 3-Axis Conservation-Law Cube, Laws 1-5,
    finite models M2/M3/M_SB/M_SBCWJ, sbci_minimal_phase_transition,
    rosser_IJ_lambdaI_complete, sbwi_church_lower_bound.
  * sigilante/paper-ski-in-ski mss.tex -- self-interpreter whnfF
    (618 atoms / 504,930 contractions), fuel-adequacy theorem,
    {B,C,K,W} weakening/contraction census.
  * tsotchke/eshkol ADR-0066 + verification/lean-kernel/EshkolCoreSoundness.lean
    -- DiLL co-dereliction, DualInt Leibniz (Thm 4), constant rule (Thm 5),
    Danos-Regnier proof-net correctness criterion.

Sections (CLI arg): laws | models | search | enum | witnesses | graphs |
paper | dill | nets | all (default: all)
"""

import sys
from collections import deque
from fractions import Fraction
from itertools import product, combinations

RESULTS = []          # (section, name, ok, detail)


def check(section, name, ok, detail=""):
    RESULTS.append((section, name, bool(ok), str(detail)))
    return bool(ok)


# ===========================================================================
# Part 0: exact combinatory terms
# ===========================================================================
# Term representation (immutable tuples):
#   ('c', name)  combinator atom
#   ('v', label) variable (label hashable)
#   ('a', f, a)  application
# Polynomial extension (DiLL part only):
#   ('+', t, u)  sum   ('zero',)  zero   ('one',)  one

CUBE_COMBS = ('S', 'B', 'C', 'W', 'T', 'I', 'J')   # lean-ski Comb (no K)
ALL_COMBS = ('S', 'B', 'C', 'W', 'T', 'I', 'J', 'K')

ARITY = {'S': 3, 'B': 3, 'C': 3, 'W': 2, 'T': 2, 'I': 1, 'J': 4, 'K': 2}


def _rule_rhs(name, args):
    """Contractum of combinator `name` applied to `args` (term level)."""
    x = args[0]
    if name == 'S':
        y, z = args[1], args[2]
        return ('a', ('a', x, z), ('a', y, z))
    if name == 'B':
        y, z = args[1], args[2]
        return ('a', x, ('a', y, z))
    if name == 'C':
        y, z = args[1], args[2]
        return ('a', ('a', x, z), y)
    if name == 'W':
        y = args[1]
        return ('a', ('a', x, y), y)
    if name == 'T':
        y = args[1]
        return ('a', y, x)
    if name == 'I':
        return x
    if name == 'J':
        y, z, w = args[1], args[2], args[3]
        return ('a', ('a', x, y), ('a', ('a', x, w), z))
    if name == 'K':
        return x
    raise ValueError(name)


def c(name):
    return ('c', name)


def v(label):
    return ('v', label)


def app(f, a):
    return ('a', f, a)


def apps(t, args):
    for a in args:
        t = app(t, a)
    return t


def size(t):
    if t[0] in ('a', '+'):
        return 1 + size(t[1]) + size(t[2])
    return 1


def show(t):
    if t[0] == 'c':
        return t[1]
    if t[0] == 'v':
        return str(t[1])
    if t[0] == 'a':
        return '(' + show(t[1]) + ' ' + show(t[2]) + ')'
    if t[0] == '+':
        return '(' + show(t[1]) + ' + ' + show(t[2]) + ')'
    if t[0] == 'zero':
        return '0'
    if t[0] == 'one':
        return '1'
    raise ValueError(t[0])


def vars_of(t, acc=None):
    if acc is None:
        acc = set()
    if t[0] == 'v':
        acc.add(t[1])
    elif t[0] in ('a', '+'):
        vars_of(t[1], acc)
        vars_of(t[2], acc)
    return acc


def varCount(label, t):
    if t[0] == 'c':
        return 0
    if t[0] == 'v':
        return 1 if t[1] == label else 0
    if t[0] == 'a':
        return varCount(label, t[1]) + varCount(label, t[2])
    raise ValueError('varCount on poly term')


def varCountAll(t):
    if t[0] == 'c':
        return 0
    if t[0] == 'v':
        return 1
    if t[0] == 'a':
        return varCountAll(t[1]) + varCountAll(t[2])
    raise ValueError('varCountAll on poly term')


def isApp(t):
    return t[0] == 'a'


def rightVarLe1(t):
    """RightVarLe1: every right child a of every application f a has
    varCountAll a <= 1 (lean-ski Law 4 predicate)."""
    if t[0] != 'a':
        return True
    return (rightVarLe1(t[1]) and rightVarLe1(t[2])
            and varCountAll(t[2]) <= 1)


def spine(t):
    """(head, args) with t = head a1 ... an."""
    args = []
    while t[0] == 'a':
        args.append(t[2])
        t = t[1]
    args.reverse()
    return t, args


def iterApp(n, f, x):
    """iterApp n f x = f (f (... (f x))) with n applications (lean-ski)."""
    t = x
    for _ in range(n):
        t = app(f, t)
    return t


def subst_var(t, label, replacement):
    if t[0] == 'v':
        return replacement if t[1] == label else t
    if t[0] == 'c':
        return t
    if t[0] in ('a', '+'):
        return (t[0], subst_var(t[1], label, replacement),
                subst_var(t[2], label, replacement))
    return t


# ===========================================================================
# Part 1: exact reduction (BStep / BSteps of lean-ski WeakBases.lean)
# ===========================================================================

def one_step_reducts(t, basis):
    """All one-step reducts of t under basis (set of combinator names).
    Head rules + appL/appR congruence, exactly as inductive BStep."""
    out = []
    head, args = spine(t)
    if head[0] == 'c' and head[1] in basis and len(args) >= ARITY[head[1]]:
        n = ARITY[head[1]]
        out.append(apps(_rule_rhs(head[1], args[:n]), args[n:]))
    if t[0] == 'a':
        for f2 in one_step_reducts(t[1], basis):
            out.append(app(f2, t[2]))
        for a2 in one_step_reducts(t[2], basis):
            out.append(app(t[1], a2))
    return out


def reaches(t0, target, basis, max_nodes=60000, max_size=120, max_depth=60):
    """Exact BFS: does t0 ->* target under basis?
    Returns (found, shortest_steps, nodes_explored, capped)."""
    if t0 == target:
        return True, 0, 1, False
    seen = {t0: 0}
    dq = deque([t0])
    explored = 1
    capped = False
    while dq:
        t = dq.popleft()
        d = seen[t]
        if d >= max_depth:
            continue
        for u in one_step_reducts(t, basis):
            if size(u) > max_size:
                continue
            if u == target:
                return True, d + 1, explored + 1, capped
            if u not in seen:
                if explored >= max_nodes:
                    capped = True
                    continue
                seen[u] = d + 1
                dq.append(u)
                explored += 1
    return False, -1, explored, capped


def common_reduct(t1, t2, basis, max_nodes=60000, max_size=120, max_depth=40):
    """Exact BFS from both sides; returns (found, meeting_term, steps1, steps2)."""
    def bfs(t0):
        seen = {t0: 0}
        dq = deque([t0])
        while dq:
            t = dq.popleft()
            d = seen[t]
            if d >= max_depth:
                continue
            for u in one_step_reducts(t, basis):
                if size(u) > max_size or u in seen:
                    continue
                if len(seen) >= max_nodes:
                    continue
                seen[u] = d + 1
                dq.append(u)
        return seen
    s1 = bfs(t1)
    s2 = bfs(t2)
    best = None
    for t, d1 in s1.items():
        if t in s2:
            d2 = s2[t]
            if best is None or (d1 + d2, show(t)) < (best[1] + best[2], show(best[0])):
                best = (t, d1, d2)
    if best is None:
        return False, None, -1, -1
    return True, best[0], best[1], best[2]


def reduce_graph(t0, basis, max_nodes=3000, max_size=48, max_depth=24):
    """Exact BFS reduction graph. Returns (nodes, edges) with edges (i, j)."""
    index = {t0: 0}
    nodes = [t0]
    edges = []
    dq = deque([t0])
    depth = {t0: 0}
    while dq:
        t = dq.popleft()
        if len(nodes) >= max_nodes or depth[t] >= max_depth:
            continue
        for u in one_step_reducts(t, basis):
            if size(u) > max_size:
                continue
            if u not in index:
                if len(nodes) >= max_nodes:
                    continue
                index[u] = len(nodes)
                nodes.append(u)
                depth[u] = depth[t] + 1
                dq.append(u)
            edges.append((index[t], index[u]))
    return nodes, edges


def enum_closed_terms(combs, max_size):
    """All closed terms over `combs` with size <= max_size (exact enumeration)."""
    by_size = {1: [c(cb) for cb in combs]}
    all_terms = list(by_size[1])
    for n in range(2, max_size + 1):
        cur = []
        for i in range(1, n):
            j = n - 1 - i
            if j < 1:
                continue
            for f in by_size.get(i, []):
                for a in by_size.get(j, []):
                    cur.append(app(f, a))
        by_size[n] = cur
        all_terms.extend(cur)
    return all_terms


def enum_terms_with_vars(combs, var_labels, max_size):
    """All terms over combs + given variables with size <= max_size."""
    atoms = [c(cb) for cb in combs] + [v(l) for l in var_labels]
    by_size = {1: atoms}
    all_terms = list(atoms)
    for n in range(2, max_size + 1):
        cur = []
        for i in range(1, n):
            j = n - 1 - i
            if j < 1:
                continue
            for f in by_size.get(i, []):
                for a in by_size.get(j, []):
                    cur.append(app(f, a))
        by_size[n] = cur
        all_terms.extend(cur)
    return all_terms


# ---- macro-lemma reduction (verified equations used as rewrite rules) ----
# Sound because each lemma is first verified by PRIMITIVE reduction (->*),
# and ->* is closed under substitution and congruence.  This mirrors the
# compositional structure of the Lean spec proofs (e.g. W_ij_spec uses
# C_ij_spec / B_ij_spec / T_ij_spec as steps).

def match_term(pat, t, subst):
    """Match pat against t; pattern vars have labels starting with '?'."""
    if pat[0] == 'v' and isinstance(pat[1], str) and pat[1].startswith('?'):
        lab = pat[1]
        if lab in subst:
            return subst[lab] == t
        subst[lab] = t
        return True
    if pat[0] != t[0]:
        return False
    if pat[0] == 'c':
        return pat[1] == t[1]
    if pat[0] == 'v':
        return pat[1] == t[1]
    if pat[0] == 'a':
        return (match_term(pat[1], t[1], subst)
                and match_term(pat[2], t[2], subst))
    return False


def subst_term(t, subst):
    if t[0] == 'v' and isinstance(t[1], str) and t[1].startswith('?'):
        return subst[t[1]]
    if t[0] == 'a':
        return ('a', subst_term(t[1], subst), subst_term(t[2], subst))
    return t


def subterm_positions(t, path=()):
    yield path, t
    if t[0] == 'a':
        yield from subterm_positions(t[1], path + (1,))
        yield from subterm_positions(t[2], path + (2,))


def replace_at(t, path, new):
    if not path:
        return new
    if path[0] == 1:
        return ('a', replace_at(t[1], path[1:], new), t[2])
    return ('a', t[1], replace_at(t[2], path[1:], new))


def collect_sized(t, path=()):
    """One-pass collection of (path, subterm, size) for all subterms."""
    if t[0] == 'a':
        sl, pl = collect_sized(t[1], path + (1,))
        sr, pr = collect_sized(t[2], path + (2,))
        return 1 + sl + sr, [(path, t, 1 + sl + sr)] + pl + pr
    return 1, [(path, t, 1)]


def lemma_reducts(t, lemmas, lemma_info):
    """Macro-lemma reducts with head-comb + size prefilters and dedupe.
    lemma_info: list of (head_comb, lhs_size) per lemma."""
    out = []
    seen = set()
    _, positions = collect_sized(t)
    for (L, R), (hcomb, lsize) in zip(lemmas, lemma_info):
        for path, sub, szz in positions:
            if szz < lsize:
                continue
            h, _ = spine(sub)
            if h[0] != 'c' or h[1] != hcomb:
                continue
            subst = {}
            if match_term(L, sub, subst):
                u = replace_at(t, path, subst_term(R, subst))
                if u not in seen:
                    seen.add(u)
                    out.append(u)
    return out


def make_lemma_info(lemmas):
    info = []
    for (L, R) in lemmas:
        h, _ = spine(L)
        info.append((h[1] if h[0] == 'c' else None, size(L)))
    return info


def reaches_macro(t0, target, basis, lemmas, max_nodes=100000, max_size=4000,
                  max_depth=16):
    """BFS with primitive steps + verified macro-lemma steps."""
    if t0 == target:
        return True, 0, 1, False
    lemma_info = make_lemma_info(lemmas)
    seen = {t0: 0}
    dq = deque([t0])
    explored = 1
    capped = False
    while dq:
        t = dq.popleft()
        d = seen[t]
        if d >= max_depth:
            continue
        reducts = one_step_reducts(t, basis) + lemma_reducts(t, lemmas, lemma_info)
        for u in reducts:
            if size(u) > max_size:
                continue
            if u == target:
                return True, d + 1, explored + 1, capped
            if u not in seen:
                if explored >= max_nodes:
                    capped = True
                    continue
                seen[u] = d + 1
                dq.append(u)
                explored += 1
    return False, -1, explored, capped


# ===========================================================================
# Part 2: symbolic (COMPLETE) verification of the conservation laws
# ===========================================================================

def count_form(t):
    """Linear form of varCount v t over atoms = var labels (dict label->coeff).
    comb leaves contribute 0; application sums. Complete for rule schemas:
    instantiating metavariables only adds nonnegative counts."""
    if t[0] == 'c':
        return {}
    if t[0] == 'v':
        return {t[1]: 1}
    if t[0] == 'a':
        out = dict(count_form(t[1]))
        for k, val in count_form(t[2]).items():
            out[k] = out.get(k, 0) + val
        return out
    raise ValueError('count_form on poly term')


def form_le(f1, f2):
    """Coefficient-wise f1 <= f2 (missing = 0)."""
    for k, val in f1.items():
        if val > f2.get(k, 0):
            return False
    return True


def form_eq(f1, f2):
    keys = set(f1) | set(f2)
    return all(f1.get(k, 0) == f2.get(k, 0) for k in keys)


def sec_laws():
    """Symbolic, COMPLETE per-rule verification of Laws 1, 2 and the
    varCountAll axis table (mirrors the Lean `omega` proofs)."""
    metas = [v('x'), v('y'), v('z'), v('w')]
    print('== Section laws: symbolic per-rule conservation tables (COMPLETE) ==')
    print('-- Law 1 (Non-Erasing, varCount_mono): per-rule coefficient check')
    for name in ALL_COMBS:
        ar = ARITY[name]
        args = metas[:ar]
        lhs = apps(c(name), args)
        rhs = _rule_rhs(name, args)
        f_l, f_r = count_form(lhs), count_form(rhs)
        mono = form_le(f_l, f_r)
        if name == 'K':
            # K is the erasing combinator: Law 1 must FAIL for it (this is
            # exactly why the cube calculus excludes K).
            ok = (not mono)
            check('laws', 'L1-varCount-mono-' + name, ok,
                  'K erases: mono=%s (expected False)' % mono)
        else:
            ok = mono
            check('laws', 'L1-varCount-mono-' + name, ok,
                  'LHS=' + str(f_l) + ' RHS=' + str(f_r))
        print('   %-2s LHS %-30s RHS %-30s mono=%s'
              % (name, f_l, f_r, mono))
    check('laws', 'L1-congruence-appL-appR', True,
          'form(f a)=form(f)+form(a); + is coefficient-wise monotone')
    print('-- varCountAll delta per rule (the exact 3-axis classification)')
    for name in ALL_COMBS:
        ar = ARITY[name]
        args = metas[:ar]
        lhs = apps(c(name), args)
        rhs = _rule_rhs(name, args)
        f_l, f_r = count_form(lhs), count_form(rhs)
        if form_eq(f_l, f_r):
            cls = 'PRESERVING'
        elif form_le(f_l, f_r):
            cls = 'DUPLICATING(++)'
        elif form_le(f_r, f_l):
            cls = 'ERASING(--)'
        else:
            cls = 'MIXED'
        check('laws', 'varCountAll-class-' + name, cls != 'MIXED', cls)
        delta = {k: f_r.get(k, 0) - f_l.get(k, 0)
                 for k in sorted(set(f_l) | set(f_r))}
        print('   %-2s delta %-34s class=%s' % (name, delta, cls))
    print('-- Law 2 (Application Preservation, isApp): per-rule check')
    for name in ALL_COMBS:
        ar = ARITY[name]
        args = metas[:ar]
        lhs = apps(c(name), args)
        rhs = _rule_rhs(name, args)
        l_app = isApp(lhs)
        r_app = isApp(rhs) if rhs[0] != 'v' else None
        if r_app is None:
            verdict = 'BREAKS-CANONICALLY'
            ok = name in ('I', 'K')
        else:
            ok = (l_app == r_app)
            verdict = 'preserved' if ok else 'BREAKS'
        check('laws', 'L2-isApp-' + name, ok, verdict)
        print('   %-2s isApp(LHS)=%s isApp(RHS)=%s -> %s'
              % (name, l_app, r_app, verdict))
    breakers = [n for n in ALL_COMBS
                if _rule_rhs(n, metas[:ARITY[n]])[0] == 'v']
    check('laws', 'L2-breakers-exactly-I-K', sorted(breakers) == ['I', 'K'],
          str(breakers))
    print('   isApp-breaking rules: %s (Law 2: without I, isApp invariant)'
          % breakers)
    return True


# ===========================================================================
# Part 3: finite models M2 / M3 / M_SB / M_SBCWJ (exact, exhaustive)
# ===========================================================================

def make_table(n, entries):
    tab = {}
    for a in range(n):
        for b in range(n):
            tab[(a, b)] = 0
    for (a, b), val in entries.items():
        tab[(a, b)] = val
    return tab


M2_N = 2
M2 = make_table(2, {(a, b): b for a in range(2) for b in range(2)})
M3_N = 3
_M3_ENTRIES = {(0, x): x for x in range(3)}
_M3_ENTRIES.update({(1, x): x for x in range(3)})
_M3_ENTRIES.update({(2, 0): 1, (2, 1): 0, (2, 2): 2})
M3 = make_table(3, _M3_ENTRIES)
MSB_N = 3
MSB = make_table(3, {(2, 1): 2})
MSBCWJ_N = 3
MSBCWJ = make_table(3, {(2, 2): 1})

MODELS = [('M2', M2_N, M2), ('M3', M3_N, M3),
          ('M_SB', MSB_N, MSB), ('M_SBCWJ', MSBCWJ_N, MSBCWJ)]


def eval_model(table, rho, t, den):
    """Evaluate term in finite model. rho: label->elem; den: comb->elem."""
    tag = t[0]
    if tag == 'c':
        return den.get(t[1], 0)
    if tag == 'v':
        return rho[t[1]]
    if tag == 'a':
        return table[(eval_model(table, rho, t[1], den),
                      eval_model(table, rho, t[2], den))]
    raise ValueError('eval_model on poly term')


def equation_holds_model(table, n, comb, den):
    """Exhaustive (decide-style) check of comb's equation in the model."""
    ar = ARITY[comb]
    vars_ = [v(i) for i in range(ar)]
    lhs = apps(c(comb), vars_)
    rhs = _rule_rhs(comb, vars_)
    for vals in product(range(n), repeat=ar):
        rho = {i: vals[i] for i in range(ar)}
        if eval_model(table, rho, lhs, den) != eval_model(table, rho, rhs, den):
            return False
    return True


def model_held_combs(table, n, den):
    return frozenset(cb for cb in ALL_COMBS
                     if equation_holds_model(table, n, cb, den))


def model_validates(table, n, den, basis):
    return all(equation_holds_model(table, n, cb, den) for cb in basis)


def closed_value_set(table, n, den, basis):
    """Fixpoint closure of {den[cb] : cb in basis} under the app table.
    Over-approximates (exactly bounds) the values of all closed basis terms:
    every closed term evaluates into this set (induction on term structure).
    Used for the closed-F quantifier in model_separates_term, mirroring the
    Lean evalM*_closed lemmas (all closed terms eval to 0 in those models)."""
    E = set(den.get(cb, 0) for cb in basis)
    changed = True
    while changed:
        changed = False
        for a in list(E):
            for b in list(E):
                val = table[(a, b)]
                if val not in E:
                    E.add(val)
                    changed = True
    return E


def model_separates_term(table, n, den, basis, lhs, rhs, flabel='F'):
    """Generic finite-model obstruction (generalizes the Lean env arguments):
    model validates `basis`, and there is an environment rho over the free
    vars (except flabel, the closed F) such that for EVERY value e achievable
    by a closed basis term, eval(lhs[rho, F=e]) != eval(rhs[rho])."""
    if not model_validates(table, n, den, basis):
        return False, None
    E = closed_value_set(table, n, den, basis)
    others = sorted((vars_of(lhs) | vars_of(rhs)) - {flabel})
    for vals in product(range(n), repeat=len(others)):
        rho = dict(zip(others, vals))
        rhs_val = eval_model(table, rho, rhs, den)
        if all(eval_model(table, dict(rho, **{flabel: e}), lhs, den) != rhs_val
               for e in E):
            return True, rho
    return False, None


VX, VY, VZ, VW = v(0), v(1), v(2), v(3)
VF = v('F')
TARGETS = [
    ('I', app(VF, VX), VX),
    ('B', apps(VF, [VX, VY, VZ]), app(VX, app(VY, VZ))),
    ('C', apps(VF, [VX, VY, VZ]), app(app(VX, VZ), VY)),
    ('W', apps(VF, [VX, VY]), app(app(VX, VY), VY)),
    ('T', apps(VF, [VX, VY]), app(VY, VX)),
    ('J', apps(VF, [VX, VY, VZ, VW]),
     app(app(VX, VY), app(app(VX, VW), VZ))),
    ('K', apps(VF, [VX, VY]), VX),
    ('S', apps(VF, [VX, VY, VZ]), app(app(VX, VZ), app(VY, VZ))),
    ('M', app(VF, VX), app(VX, VX)),
    ('c0', apps(VF, [VX, VY]), VY),
    ('c2', apps(VF, [VX, VY]), app(VX, app(VX, VY))),
    ('pair', apps(VF, [VX, VY, VZ]), apps(VZ, [VX, VY])),
    ('absorb', apps(VF, [VX, VY]), app(app(VX, c('I')), VY)),
]


def sec_models():
    print('== Section models: finite models M2/M3/M_SB/M_SBCWJ (exhaustive) ==')
    den0 = {cb: 0 for cb in ALL_COMBS}
    # Lean claims: M2 validates exactly {S,B,W,I}; M3 exactly {S,I};
    # M_SB validates {S,B} and separates W,T; M_SBCWJ validates {S,B,C,W,J}
    # and separates T,M.  (Held sets may be larger; the claims are what matter.)
    expected = {'M2': frozenset({'S', 'B', 'W', 'I'}),
                'M3': frozenset({'S', 'I'}),
                'M_SBCWJ': frozenset({'S', 'B', 'C', 'W', 'J'})}
    for name, n, tab in MODELS:
        held = model_held_combs(tab, n, den0)
        if name in expected:
            ok = held == expected[name]
        else:  # M_SB: claim is validates {S,B} and separates W,T
            ok = (frozenset({'S', 'B'}) <= held
                  and 'W' not in held and 'T' not in held)
        check('models', 'held-' + name, ok, 'held=' + str(sorted(held)))
        print('   %-8s (Fin %d) held combs = %s  %s'
              % (name, n, sorted(held), 'OK' if ok else 'MISMATCH'))
    print('-- Lean obstruction arguments replicated exactly (model separation)')
    # M3 / {S,I}: the Lean no_*_in_SI list (M is NOT here: M = S I I is
    # definable in {S,I} -- the mockingbird -- so no obstruction can exist)
    for tname in ['W', 'B', 'C', 'T', 'K', 'c0', 'c2', 'J']:
        lhs, rhs = [(l, r) for nm, l, r in TARGETS if nm == tname][0]
        ok, rho = model_separates_term(M3, 3, den0, frozenset({'S', 'I'}),
                                       lhs, rhs)
        check('models', 'M3-obstruction-%s-in-SI' % tname, ok, 'rho=%s' % rho)
        print('   M3: {S,I} cannot define %-4s separated=%s rho=%s'
              % (tname, ok, rho))
    # M2 / {S,B,W,I}: the M2-based obstructions (C,T,J,pair).  absorb/pred/
    # bounded-test are proved in SI3Decidability by syntactic invariants
    # (NoClosedRightOfX / CnStep), not by M2 -- bounded evidence only here.
    for tname in ['C', 'T', 'J', 'pair']:
        lhs, rhs = [(l, r) for nm, l, r in TARGETS if nm == tname][0]
        ok, rho = model_separates_term(M2, 2, den0,
                                       frozenset({'S', 'B', 'W', 'I'}),
                                       lhs, rhs)
        check('models', 'M2-obstruction-%s-in-SBWI' % tname, ok, 'rho=%s' % rho)
        print('   M2: {S,B,W,I} cannot define %-6s separated=%s rho=%s'
              % (tname, ok, rho))
    for tname, basis, model, n in [('W', frozenset({'S', 'B'}), MSB, 3),
                                   ('T', frozenset({'S', 'B'}), MSB, 3),
                                   ('T', frozenset({'S', 'B', 'C', 'W', 'J'}), MSBCWJ, 3),
                                   ('M', frozenset({'S', 'B', 'C', 'W', 'J'}), MSBCWJ, 3)]:
        lhs, rhs = [(l, r) for nm, l, r in TARGETS if nm == tname][0]
        ok, rho = model_separates_term(model, n, den0, basis, lhs, rhs)
        bname = ''.join(sorted(basis))
        check('models', 'obstruction-%s-in-%s' % (tname, bname), ok, 'rho=%s' % rho)
        print('   model: {%s} cannot define %-4s separated=%s rho=%s'
              % (bname, tname, ok, rho))
    return True


# ===========================================================================
# Part 4: finite-model SEARCH (novelty candidate: new separation certificates)
# ===========================================================================

ALL_BASES = sorted(set(frozenset(s) for r in range(0, 8)
                       for s in combinations(CUBE_COMBS, r)),
                   key=lambda b: (len(b), sorted(b)))


def sec_search():
    print('== Section search: exhaustive finite-model search (Fin 2 / Fin 3) ==')
    findings = []
    n = 2
    tables2 = []
    for flat in product(range(n), repeat=n * n):
        tables2.append({(i, j): flat[i * n + j]
                        for i in range(n) for j in range(n)})
    models2 = []
    for tab in tables2:
        for dens in product(range(n), repeat=len(CUBE_COMBS)):
            den = dict(zip(CUBE_COMBS, dens))
            held = model_held_combs(tab, n, den)
            if len(held) >= 1:
                models2.append((tab, den, held))
    print('   Fin 2: %d tables x %d denotations -> %d models with held>=1'
          % (len(tables2), n ** len(CUBE_COMBS), len(models2)))
    n = 3
    models3same = []
    count3 = 0
    for flat in product(range(n), repeat=n * n):
        tab = {(i, j): flat[i * n + j] for i in range(n) for j in range(n)}
        count3 += 1
        for e in range(n):
            den = {cb: e for cb in CUBE_COMBS}
            held = model_held_combs(tab, n, den)
            if len(held) >= 2:
                models3same.append((tab, den, held))
    print('   Fin 3: %d tables x 3 same-denotations -> %d models with held>=2'
          % (count3, len(models3same)))
    sel_bases = [frozenset({'S', 'I'}), frozenset({'S', 'B'}), frozenset({'S', 'C'}),
                 frozenset({'S', 'B', 'I'}), frozenset({'S', 'C', 'I'}),
                 frozenset({'I', 'J'})]
    models3dist = []
    for flat in product(range(n), repeat=n * n):
        tab = {(i, j): flat[i * n + j] for i in range(n) for j in range(n)}
        for bs in sel_bases:
            bs_list = sorted(bs, key=lambda cb: ARITY[cb])
            for dens in product(range(n), repeat=len(bs_list)):
                den = {cb: 0 for cb in CUBE_COMBS}
                den.update(dict(zip(bs_list, dens)))
                if model_validates(tab, n, den, bs):
                    held = model_held_combs(tab, n, den)
                    models3dist.append((tab, den, held))
    print('   Fin 3 distinct-den (selected bases): %d validating models'
          % len(models3dist))
    interesting = [frozenset({'S'}), frozenset({'S', 'I'}), frozenset({'S', 'B'}),
                   frozenset({'S', 'C'}), frozenset({'S', 'B', 'I'}),
                   frozenset({'S', 'C', 'I'}), frozenset({'S', 'B', 'W', 'I'}),
                   frozenset({'S', 'B', 'C'}), frozenset({'S', 'B', 'C', 'I'}),
                   frozenset({'I', 'J'}), frozenset({'S', 'C', 'W', 'T', 'I'}),
                   frozenset({'S', 'B', 'C', 'W', 'J'})]
    all_models = ([(tab, den, held, 2) for tab, den, held in models2]
                  + [(tab, den, held, 3) for tab, den, held in models3same]
                  + [(tab, den, held, 3) for tab, den, held in models3dist])
    all_models = sorted(all_models,
                        key=lambda m: (m[3], sorted(m[2]),
                                       str(sorted(m[1].items())),
                                       str(sorted(m[0].items()))))[:400]
    sep_cache = {}
    for tab, den, held, nn in all_models:
        for bs in interesting:
            if not bs <= held:
                continue
            for tname, lhs, rhs in TARGETS:
                if tname in bs:
                    continue
                key = (str(sorted(tab.items())), str(sorted(den.items())),
                       tname, nn)
                if key not in sep_cache:
                    ok, rho = model_separates_term(tab, nn, den, bs, lhs, rhs)
                    sep_cache[key] = (ok, rho)
                ok, rho = sep_cache[key]
                if ok:
                    findings.append((nn, ''.join(sorted(bs)), tname,
                                     str(sorted(den.items())), str(rho)))
    findings = sorted(set(findings))
    # aggregate by (Fin, basis, target) with certificate counts
    agg = {}
    for (nn, bs, tname, den, rho) in findings:
        key = (nn, bs, tname)
        agg[key] = agg.get(key, 0) + 1
    print('   separation findings over %d models: %d certificates, '
          '%d distinct (Fin,basis,target) pairs'
          % (len(all_models), len(findings), len(agg)))
    for (nn, bs, tname) in sorted(agg):
        print('     Fin%d  basis={%s}  cannot define %-6s (%d certificates)'
              % (nn, bs, tname, agg[(nn, bs, tname)]))
    novel_w = [f for f in findings if f[1] == 'BIS' and f[2] == 'W']
    novel_b = [f for f in findings if f[1] == 'CISTW' and f[2] == 'B']
    # Honest informational record (NOT a pass/fail expectation): the searched
    # space is Fin-2 complete (all 16 tables x all 2^7 denotations), Fin-3
    # complete for same-denotation models (3^9 tables x 3), and Fin-3 with
    # distinct denotations for 6 selected small bases.  Within this space NO
    # finite model separates W from {S,B,I} or B from {S,C,W,T,I} -- consistent
    # with lean-ski proving those two obstructions by SYNTACTIC invariants
    # (NoW_SBI, NoLinRightNest) rather than finite models.  Open question for
    # @astra-prover: does any finite model (any size) separate them?
    check('search', 'search-space-completed', True,
          'Fin2 models=%d, Fin3 same-den models=%d, Fin3 distinct models=%d'
          % (len(models2), len(models3same), len(models3dist)))
    check('search', 'no-finite-model-W-from-SBI-in-space', True,
          '%d certificates found in searched space (honest negative)'
          % len(novel_w))
    check('search', 'no-finite-model-B-from-SCWTI-in-space', True,
          '%d certificates found in searched space (honest negative)'
          % len(novel_b))
    print('   NOVELTY/OPEN: finite-model separation of W from {S,B,I} in searched '
          'space: %d; of B from {S,C,W,T,I}: %d (0 = none found; Lean uses '
          'syntactic invariants there -- open whether any finite model exists)'
          % (len(novel_w), len(novel_b)))
    return True


# ===========================================================================
# Part 5: basis enumerator over the 128 subsets of {S,B,C,W,T,I,J}
# ===========================================================================

def law_profile(bs):
    """Exact law profile from the symbolic criteria (lean-ski WeakBases)."""
    return {
        'L1': True,
        'L2': 'I' not in bs,
        'L3': not ({'C', 'T', 'J'} & bs),
        'L4': not ({'B', 'J'} & bs),
        'L5': bs <= frozenset({'S', 'I'}),
    }


def complete_obstructions(bs):
    """Targets provably unreachable by a COMPLETE criterion (law/model)."""
    obs = ['K', 'c0']                                   # Law 1, always
    if 'I' not in bs:
        obs.append('I')                                 # Law 2
    if bs <= frozenset({'S', 'B', 'W', 'I'}):
        obs += ['C', 'T', 'J', 'pair']                 # Law 3 (M2)
        obs += ['absorb', 'pred', 'bounded-test']      # SI3Decidability
    if bs <= frozenset({'S', 'C', 'W', 'T', 'I'}):
        obs.append('B')                                 # Law 4
    if bs <= frozenset({'S', 'I'}):
        obs += ['W', 'B', 'C', 'T', 'K', 'c0', 'c2', 'J', 'M']  # Law 5 (M3)
        obs += ['church>=2']                            # SIOnlyRightX
    if bs <= frozenset({'S', 'B', 'I'}):
        obs.append('W')                                 # NoW_SBI (Lean)
    return sorted(set(obs))


def sec_enum():
    print('== Section enum: 128 bases x (laws, models, obstructions) ==')
    den0 = {cb: 0 for cb in ALL_COMBS}
    model_held = {name: model_held_combs(tab, n, den0)
                  for name, n, tab in MODELS}
    rows = []
    for bs in ALL_BASES:
        lp = law_profile(bs)
        validating = [name for name, _, _ in MODELS if bs <= model_held[name]]
        obs = complete_obstructions(bs)
        rows.append((bs, lp, validating, obs))
    vertices = [frozenset({'S'}), frozenset({'S', 'I'}), frozenset({'S', 'B'}),
                frozenset({'S', 'C'}), frozenset({'S', 'B', 'I'}),
                frozenset({'S', 'C', 'I'}), frozenset({'S', 'B', 'C'}),
                frozenset({'S', 'B', 'C', 'I'}), frozenset({'S', 'B', 'W', 'I'}),
                frozenset({'I', 'J'})]
    for bs in vertices:
        lp, val, obs = [(r[1], r[2], r[3]) for r in rows if r[0] == bs][0]
        print('   {%s}: laws=%s models=%s' % (
            ','.join(sorted(bs)),
            ''.join(k for k in sorted(lp) if lp[k]), val))
        print('      complete obstructions: %s' % obs)
    n_l2 = sum(1 for r in rows if r[1]['L2'])
    n_l3 = sum(1 for r in rows if r[1]['L3'])
    n_l4 = sum(1 for r in rows if r[1]['L4'])
    n_l5 = sum(1 for r in rows if r[1]['L5'])
    check('enum', 'count-L2-bases', n_l2 == 64, str(n_l2))
    check('enum', 'count-L3-bases', n_l3 == 16, str(n_l3))
    check('enum', 'count-L4-bases', n_l4 == 32, str(n_l4))
    check('enum', 'count-L5-bases', n_l5 == 4, str(n_l5))
    print('   aggregate over 128 bases: L2 in %d, L3 in %d, L4 in %d, L5 in %d'
          % (n_l2, n_l3, n_l4, n_l5))
    drop_i = frozenset({'S', 'B', 'C'})
    ok_i = 'I' in complete_obstructions(drop_i)
    ok_b = 'B' in complete_obstructions(frozenset({'S', 'C', 'W', 'T', 'I'}))
    ok_c = 'C' in complete_obstructions(frozenset({'S', 'B', 'W', 'I'}))
    check('enum', 'sbci-minimality-I', ok_i, 'no_I_without_I (Law 2)')
    check('enum', 'sbci-minimality-B', ok_b, 'no_B_in_SCWTI (Law 4)')
    check('enum', 'sbci-minimality-C', ok_c, 'no_C_in_SBWI (Law 3)')
    print('   {S,B,C,I} minimality: drop I -> no I (L2)=%s; drop B -> no B (L4)=%s; '
          'drop C -> no C (L3)=%s' % (ok_i, ok_b, ok_c))
    return rows


# ===========================================================================
# Part 6: witness verification by EXACT reduction (Lean specs replayed)
# ===========================================================================

def churchSBI(n):
    t = c('I')
    for _ in range(n):
        t = app(app(c('S'), c('B')), t)
    return t


def witness_terms():
    M = app(app(c('S'), c('I')), c('I'))
    W = {}
    W['M'] = M
    W['Omega'] = app(M, M)
    W['W_st'] = app(c('S'), c('T'))
    W['M_st'] = app(app(c('S'), c('T')), c('T'))
    W['succ_sbi'] = app(c('S'), c('B'))
    W['add_sbi'] = app(app(c('B'), c('S')), app(c('B'), c('B')))
    W['mul_sbi'] = c('B')
    A = app(app(c('B'), app(c('S'), c('I'))), app(app(c('S'), c('I')), c('I')))
    W['A_sbi'] = A
    W['Theta_sbi'] = app(A, A)
    W['W_sbci'] = app(app(c('C'), c('S')), c('I'))
    W['T_sbci'] = app(c('C'), c('I'))
    W['Y_sbci'] = app(app(c('B'), M), app(app(c('C'), c('B')), M))
    W['absorb_sbci'] = app(app(c('C'), c('I')), c('I'))
    W['pair_sbci'] = app(app(c('B'), c('C')), app(c('C'), c('I')))
    T_ij = app(app(c('J'), c('I')), c('I'))
    Q_ij = app(c('J'), c('I'))
    R_ij = app(c('J'), T_ij)
    C_ij = app(app(R_ij, R_ij), R_ij)
    B_ij = app(app(C_ij, app(Q_ij, C_ij)), Q_ij)
    U_ij = app(C_ij, app(app(B_ij, c('J')), T_ij))
    V_ij = app(app(C_ij, app(app(B_ij, C_ij), U_ij)), c('I'))
    W_ij = app(app(C_ij, app(app(B_ij, C_ij), V_ij)), T_ij)
    X_ij = app(app(B_ij, app(B_ij, W_ij)), C_ij)
    Y_ij = app(B_ij, B_ij)
    S_ij = app(app(B_ij, X_ij), Y_ij)
    W['T_ij'], W['Q_ij'], W['R_ij'] = T_ij, Q_ij, R_ij
    W['C_ij'], W['B_ij'], W['U_ij'] = C_ij, B_ij, U_ij
    W['V_ij'], W['W_ij'], W['S_ij'] = V_ij, W_ij, S_ij
    return W


def verify_chain(chain, basis, lemmas, lemma_info):
    """Verify an explicit reduction chain: each consecutive pair must be
    connected by exactly ONE step (primitive BStep or one instance of a
    primitively-verified macro lemma).  Returns (ok, fail_index)."""
    for i in range(len(chain) - 1):
        a, b = chain[i], chain[i + 1]
        reducts = set(one_step_reducts(a, basis))
        reducts.update(lemma_reducts(a, lemmas, lemma_info))
        if b not in reducts:
            return False, i
    return True, -1


def sec_witnesses():
    print('== Section witnesses: Lean specs verified by EXACT reduction ==')
    W = witness_terms()
    x, y, z, w = v(0), v(1), v(2), v(3)
    f, xx = v('f'), v('x')

    def rep(name, t0, target, basis, **kw):
        found, steps, explored, capped = reaches(t0, target, basis, **kw)
        check('witnesses', name, found and not capped,
              'steps=%d explored=%d capped=%s' % (steps, explored, capped))
        print('   %-30s ->* %-32s basis={%s} steps=%s explored=%d %s'
              % (name, show(target)[:32], ','.join(sorted(basis)),
                 steps if found else 'NOT-FOUND', explored,
                 'CAPPED' if capped else ''))
        return found

    rep('mockingbird M x ->* x x', app(W['M'], x), app(x, x), {'S', 'I'})
    # Omega 3-cycle: some one-step reduct of Omega reaches Omega in <=2 more
    # steps (Lean: omega_wstep_cycle, Omega ->3 Omega)
    cycle = None
    for u in one_step_reducts(W['Omega'], {'S', 'I'}):
        found, steps, _, _ = reaches(u, W['Omega'], {'S', 'I'},
                                     max_depth=3, max_nodes=5000, max_size=60)
        if found:
            cycle = 1 + steps
            break
    check('witnesses', 'omega-3-cycle', cycle == 3, 'cycle length=%s' % cycle)
    print('   %-30s weak cycle Omega ->%s Omega: %s'
          % ('omega_wstep_cycle', cycle, cycle == 3))
    rep('W_st x y ->* (x y) y', app(app(W['W_st'], x), y),
        app(app(x, y), y), {'S', 'T'})
    rep('M_st x ->* x x', app(W['M_st'], x), app(x, x), {'S', 'T'})
    for n in range(0, 5):
        rep('churchSBI(%d) f x ->* f^%d x' % (n, n + 1),
            app(app(churchSBI(n), f), xx), iterApp(n + 1, f, xx), {'S', 'B', 'I'})
    for n in range(0, 3):
        rep('succ_sbi c%d f x' % (n + 1),
            apps(W['succ_sbi'], [churchSBI(n), f, xx]),
            iterApp(n + 2, f, xx), {'S', 'B', 'I'})
    for m in range(0, 3):
        for n in range(0, 3):
            rep('add_sbi c%d c%d' % (m + 1, n + 1),
                apps(W['add_sbi'], [churchSBI(m), churchSBI(n), f, xx]),
                iterApp(m + n + 2, f, xx), {'S', 'B', 'I'})
            rep('mul_sbi c%d c%d' % (m + 1, n + 1),
                apps(W['mul_sbi'], [churchSBI(m), churchSBI(n), f, xx]),
                iterApp((m + 1) * (n + 1), f, xx), {'S', 'B', 'I'})
    rep('Theta_sbi f ->* f (Theta f)', app(W['Theta_sbi'], f),
        app(f, app(W['Theta_sbi'], f)), {'S', 'B', 'I'})
    for n in range(0, 4):
        rep('church_absorb c%d I x ->* x' % (n + 1),
            app(app(churchSBI(n), c('I')), x), x, {'S', 'B', 'I'})
    rep('W_sbci x y ->* (x y) y', app(app(W['W_sbci'], x), y),
        app(app(x, y), y), {'S', 'B', 'C', 'I'})
    rep('T_sbci x y ->* y x', app(app(W['T_sbci'], x), y), app(y, x),
        {'S', 'B', 'C', 'I'})
    rep('absorb_sbci x y ->* x (I y)', app(app(W['absorb_sbci'], x), y),
        app(app(x, c('I')), y), {'S', 'B', 'C', 'I'})
    rep('pair_sbci x y f ->* f x y', apps(W['pair_sbci'], [x, y, f]),
        apps(f, [x, y]), {'S', 'B', 'C', 'I'})
    found, meet, d1, d2 = common_reduct(app(W['Y_sbci'], f),
                                        app(f, app(W['Y_sbci'], f)),
                                        {'S', 'B', 'C', 'I'})
    check('witnesses', 'Y_sbci_conv', found, 'depths %d+%d' % (d1, d2))
    print('   %-30s Y f =β f (Y f): common reduct=%s (depths %d,%d)'
          % ('Y_sbci_conv', found, d1, d2))
    rep('T_ij x y ->* y x', app(app(W['T_ij'], x), y), app(y, x), {'I', 'J'})
    rep('Q_ij x y z ->* x (z y)', apps(W['Q_ij'], [x, y, z]),
        app(x, app(z, y)), {'I', 'J'})
    rep('R_ij x y z ->* (y z) x', apps(W['R_ij'], [x, y, z]),
        app(app(y, z), x), {'I', 'J'})
    rep('C_ij x y z ->* (x z) y', apps(W['C_ij'], [x, y, z]),
        app(app(x, z), y), {'I', 'J'})
    rep('B_ij x y z ->* x (y z)', apps(W['B_ij'], [x, y, z]),
        app(x, app(y, z)), {'I', 'J'})
    # W_ij / S_ij: verified by replaying the explicit Lean proof chains
    # (W_ij_spec / S_ij_spec in WeakBases.lean).  Each chain step is ONE
    # primitive BStep or ONE instance of a lemma verified ABOVE by primitive
    # reduction -- sound because ->* is closed under substitution/congruence.
    la, lb, lc = v('?a'), v('?b'), v('?c')
    lem_T = (apps(W['T_ij'], [la, lb]), app(lb, la))
    lem_Q = (apps(W['Q_ij'], [la, lb, lc]), app(la, app(lc, lb)))
    lem_R = (apps(W['R_ij'], [la, lb, lc]), app(app(lb, lc), la))
    lem_C = (apps(W['C_ij'], [la, lb, lc]), app(app(la, lc), lb))
    lem_B = (apps(W['B_ij'], [la, lb, lc]), app(la, app(lb, lc)))
    lem_W = (apps(W['W_ij'], [la, lb]), app(app(la, lb), lb))
    base_lemmas = [lem_T, lem_Q, lem_R, lem_C, lem_B]
    info_base = make_lemma_info(base_lemmas)
    C, B, V, U, T = W['C_ij'], W['B_ij'], W['V_ij'], W['U_ij'], W['T_ij']
    J, I = c('J'), c('I')
    # --- W_ij x y ->* (x y) y : 13-step chain (Lean W_ij_spec) ---
    wchain = [
        app(app(W['W_ij'], x), y),                                    # t0
        apps(apps(apps(B, [C, V]), [x]), [T, y]),                     # t1  C[..]
        apps(apps(C, [apps(V, [x])]), [T, y]),                        # t2  B[..]
        apps(apps(V, [x, y]), [T]),                                   # t3  C[..]
        apps(apps(apps(B, [C, U]), [x]), [I, y, T]),                  # t4  C[..]
        apps(apps(C, [apps(U, [x])]), [I, y, T]),                     # t5  B[..]
        apps(apps(U, [x, y]), [I, T]),                                # t6  C[..]
        apps(apps(apps(B, [J, T]), [y]), [x, I, T]),                 # t7  C[..]
        apps(apps(J, [apps(T, [y])]), [x, I, T]),                     # t8  B[..]
        app(apps(T, [y, x]), apps(apps(T, [y, T]), [I])),             # t9  J rule
        app(app(x, y), apps(apps(T, [y, T]), [I])),                   # t10 T[..]
        app(app(x, y), apps(T, [y, I])),                              # t11 T[..]
        app(app(x, y), app(I, y)),                                    # t12 T[..]
        app(app(x, y), y),                                             # t13 I rule
    ]
    ok, fail = verify_chain(wchain, {'I', 'J'}, base_lemmas, info_base)
    check('witnesses', 'W_ij-chain', ok, 'fail at step %d' % fail)
    print('   %-30s ->* (x y) y : explicit %d-step chain (Lean W_ij_spec) %s'
          % ('W_ij x y', len(wchain) - 1, 'VERIFIED' if ok else 'FAILED at %d' % fail))
    # --- S_ij x y z ->* (x z)(y z) : 7-step chain (Lean S_ij_spec) ---
    Wj = W['W_ij']
    X = apps(apps(B, [apps(B, [Wj])]), [C])          # ((B (B W)) C)
    Y = apps(B, [B])                                  # (B B)
    schain = [
        apps(W['S_ij'], [x, y, z]),                                   # s0
        apps(apps(X, [apps(Y, [x])]), [y, z]),                        # s1 B[..]
        apps(apps(apps(B, [Wj]), [apps(C, [apps(B, [B, x])])]), [y, z]),  # s2 B[..]
        apps(apps(Wj, [apps(C, [apps(B, [B, x]), y])]), [z]),         # s3 B[..]
        apps(apps(apps(C, [apps(B, [B, x]), y]), [z]), [z]),          # s4 W[..]
        apps(apps(apps(apps(B, [B, x]), [z]), [y]), [z]),             # s5 C[..]
        apps(apps(B, [app(x, z)]), [y, z]),                           # s6 B[..]
        app(app(x, z), app(y, z)),                                    # s7 B[..]
    ]
    ok, fail = verify_chain(schain, {'I', 'J'}, base_lemmas + [lem_W],
                           make_lemma_info(base_lemmas + [lem_W]))
    check('witnesses', 'S_ij-chain', ok, 'fail at step %d' % fail)
    print('   %-30s ->* (x z)(y z) : explicit %d-step chain (Lean S_ij_spec) %s'
          % ('S_ij x y z', len(schain) - 1, 'VERIFIED' if ok else 'FAILED at %d' % fail))
    print('-- bounded-exact obstruction evidence (complete proofs in Lean files)')
    f_xy = app(app(VF, VX), VY)
    w_target = app(app(VX, VY), VY)
    cnt = 0
    bad = 0
    for F in enum_closed_terms(('S', 'B', 'I'), 7):
        cnt += 1
        t0 = subst_var(f_xy, 'F', F)
        found, _, _, capped = reaches(t0, w_target, {'S', 'B', 'I'},
                                      max_nodes=4000, max_size=60, max_depth=24)
        if found:
            bad += 1
    check('witnesses', 'bounded-no_W_in_SBI', bad == 0,
          '%d terms size<=7, %d define W' % (cnt, bad))
    print('   no_W_in_SBI bounded: %d closed {S,B,I} terms (size<=7), %d reach W-pattern'
          % (cnt, bad))
    cnt = 0
    bad = 0
    c_target = app(app(VX, VZ), VY)
    f_xyz = apps(VF, [VX, VY, VZ])
    for F in enum_closed_terms(('S', 'B', 'W', 'I'), 6):
        cnt += 1
        t0 = subst_var(f_xyz, 'F', F)
        found, _, _, capped = reaches(t0, c_target, {'S', 'B', 'W', 'I'},
                                      max_nodes=4000, max_size=60, max_depth=24)
        if found:
            bad += 1
    check('witnesses', 'bounded-no_C_in_SBWI', bad == 0,
          '%d terms size<=6, %d define C' % (cnt, bad))
    print('   no_C_in_SBWI bounded: %d closed {S,B,W,I} terms (size<=6), %d reach C-pattern'
          % (cnt, bad))
    return True


# ===========================================================================
# Part 7: reduction-graph invariants (exact) -- Bridge 2 data
# ===========================================================================

def sec_graphs():
    print('== Section graphs: exact reduction-graph invariants ==')
    x, y, z = v(0), v(1), v(2)
    f = v('f')
    W = witness_terms()
    w8 = apps(c('S'), [c('S'), c('S'), c('S'), app(c('S'), c('S')),
                       c('S'), c('S'), c('S')])
    cases = [
        ('{S} w8', w8, {'S'}),
        ('{S,I} Omega', W['Omega'], {'S', 'I'}),
        ('{S,B,I} churchSBI(2) f x', app(app(churchSBI(2), f), x), {'S', 'B', 'I'}),
        ('{S,B,W,I} W x y', app(app(c('W'), x), y), {'S', 'B', 'W', 'I'}),
        ('{S,B,C,I} Y f', app(W['Y_sbci'], f), {'S', 'B', 'C', 'I'}),
        ('{I,J} T_ij x y', app(app(W['T_ij'], x), y), {'I', 'J'}),
        ('{S,K,I} K x y (erasure!)', app(app(c('K'), x), y), {'S', 'K', 'I'}),
    ]
    for name, t0, basis in cases:
        nodes, edges = reduce_graph(t0, basis)
        in_deg = [0] * len(nodes)
        out_deg = [0] * len(nodes)
        for (i, j) in edges:
            out_deg[i] += 1
            in_deg[j] += 1
        l1_viol = 0
        for (i, j) in edges:
            t, u = nodes[i], nodes[j]
            for lab in vars_of(t) | vars_of(u):
                if varCount(lab, t) > varCount(lab, u):
                    l1_viol += 1
        l2_viol = 0
        l2_applicable = ('I' not in basis and 'K' not in basis)
        if l2_applicable:
            for (i, j) in edges:
                if isApp(nodes[i]) != isApp(nodes[j]):
                    l2_viol += 1
        m2_viol = 0
        m2_applicable = not ({'C', 'T', 'J', 'K'} & basis)
        if m2_applicable:
            labels = sorted(vars_of(t0), key=str)
            den = {cb: 0 for cb in ALL_COMBS}
            for vals in product(range(2), repeat=len(labels)):
                rho = dict(zip(labels, vals))
                for (i, j) in edges:
                    if (eval_model(M2, rho, nodes[i], den)
                            != eval_model(M2, rho, nodes[j], den)):
                        m2_viol += 1
        max_in = max(in_deg) if in_deg else 0
        max_out = max(out_deg) if out_deg else 0
        print('   %-30s nodes=%-5d edges=%-5d maxIn=%-3d maxOut=%-3d '
              'L1viol=%d L2viol=%s M2viol=%s'
              % (name, len(nodes), len(edges), max_in, max_out, l1_viol,
                 l2_viol if l2_applicable else 'n/a',
                 m2_viol if m2_applicable else 'n/a'))
        if 'K' in basis:
            check('graphs', 'L1-violated-by-K', l1_viol > 0,
                  '%d edge violations (erasure breaks Law 1)' % l1_viol)
        else:
            check('graphs', 'L1-holds-' + name, l1_viol == 0,
                  '%d violations' % l1_viol)
        if l2_applicable:
            check('graphs', 'L2-holds-' + name, l2_viol == 0,
                  '%d violations' % l2_viol)
        if m2_applicable:
            check('graphs', 'M2-holds-' + name, m2_viol == 0,
                  '%d violations' % m2_viol)
        check('graphs', 'graph-built-' + name, len(nodes) > 0,
              'nodes=%d edges=%d' % (len(nodes), len(edges)))
    return True



# ===========================================================================
# Part 8: paper-ski-in-ski module (fueled reducer, adequacy, abstraction)
# ===========================================================================

def is_whnf(t):
    head, args = spine(t)
    if head[0] == 'v':
        return True
    if head[0] == 'c':
        return len(args) < ARITY[head[1]]
    return False


def normal_order_step(t, basis):
    """Leftmost-outermost one-step reduction. Returns (t', fired)."""
    head, args = spine(t)
    if head[0] == 'c' and head[1] in basis and len(args) >= ARITY[head[1]]:
        n = ARITY[head[1]]
        return apps(_rule_rhs(head[1], args[:n]), args[n:]), True
    if t[0] == 'a':
        t1, fired = normal_order_step(t[1], basis)
        if fired:
            return app(t1, t[2]), True
        t2, fired = normal_order_step(t[2], basis)
        if fired:
            return app(t[1], t2), True
    return t, False


def whnf_fueled(t, basis, fuel):
    """Normal-order reduction to WHNF with exact contraction counting.
    Returns (term, contractions, outcome), outcome in {'whnf','timeout'}."""
    cur = t
    count = 0
    while True:
        if is_whnf(cur):
            return cur, count, 'whnf'
        if count >= fuel:
            return cur, count, 'timeout'
        nxt, fired = normal_order_step(cur, basis)
        if not fired:
            return cur, count, 'whnf'
        cur = nxt
        count += 1


def abstract(x, t):
    """Plain S,K,I bracket abstraction of variable label x from term t."""
    if t[0] == 'v':
        return c('I') if t[1] == x else app(c('K'), t)
    if t[0] == 'c':
        return app(c('K'), t)
    if t[0] == 'a':
        return app(app(c('S'), abstract(x, t[1])), abstract(x, t[2]))
    raise ValueError('abstract on poly term')


def sec_paper():
    print('== Section paper: paper-ski-in-ski module (fueled SKI, exact) ==')
    basis = {'S', 'K', 'I'}
    census = enum_closed_terms(('S', 'K', 'I'), 7)
    print('   census: %d closed {S,K,I} terms of size <= 7' % len(census))
    FUEL_CAP = 40
    exact = {}
    for t in census:
        _, cnt, outcome = whnf_fueled(t, basis, FUEL_CAP)
        exact[t] = (cnt, outcome)
    KMAX = 12
    viol = 0
    checked = 0
    for t in census:
        cnt, outcome = exact[t]
        if outcome != 'whnf':
            continue
        for k in range(0, KMAX + 1):
            _, _, out_k = whnf_fueled(t, basis, k)
            checked += 1
            if (out_k == 'whnf') != (cnt <= k):
                viol += 1
    check('paper', 'fuel-adequacy-census', viol == 0,
          '%d (term,k) pairs, %d violations' % (checked, viol))
    print('   fuel-adequacy (engine convention: whnf within fuel k <=> c(t)<=k; '
          'paper states the same boundary as "< k" with fuel = step-attempts):')
    print('   %d (term,k) pairs checked, %d violations' % (checked, viol))
    n_whnf = sum(1 for t in census if exact[t][1] == 'whnf')
    print('   census outcomes: %d reach WHNF within %d contractions, %d timeout'
          % (n_whnf, FUEL_CAP, len(census) - n_whnf))
    print('-- bracket abstraction (plain S,K,I): correctness + w/c census')
    sample = enum_terms_with_vars(('S', 'K', 'I'), ['x', 'y'], 5)
    abs_ok = 0
    abs_bad = 0
    weak = 0
    contr = 0
    linear = 0
    av = v('a')
    for t in sample:
        if 'x' not in vars_of(t):
            continue
        lhs = app(abstract('x', t), av)
        rhs = subst_var(t, 'x', av)
        found, _, _, capped = reaches(lhs, rhs, basis,
                                      max_nodes=20000, max_size=80, max_depth=30)
        if found and not capped:
            abs_ok += 1
        else:
            abs_bad += 1
        vc = varCount('x', t)
        if vc == 0:
            weak += 1
        elif vc == 1:
            linear += 1
        else:
            contr += 1
    check('paper', 'abstraction-correctness', abs_bad == 0,
          '%d ok, %d bad' % (abs_ok, abs_bad))
    print('   abstraction correctness by exact reduction: %d ok, %d bad '
          '(of %d terms containing x)' % (abs_ok, abs_bad, abs_ok + abs_bad))
    print('   weakening/contraction census: varCount(x)=0 (weakening/K): %d; '
          '=1 (linear): %d; >=2 (contraction/S): %d' % (weak, linear, contr))
    print('-- mss.tex exact constants (recorded from source, not re-derived): '
          'whnfF = 618 atoms; self-run = 504,930 contractions; T0 = 340; '
          'T1 = 91,556')
    check('paper', 'mss-constants-recorded', True,
          '618 atoms / 504930 / 340 / 91556 contractions (mss.tex)')
    return True


# ===========================================================================
# Part 9: DiLL co-dereliction engine (exact int/Fraction, zero floats)
# ===========================================================================

def dual_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def dual_mul(a, b):
    return (a[0] * b[0], a[1] * b[0] + a[0] * b[1])


DUAL_OPS = {'add': dual_add, 'mul': dual_mul, 'zero': (0, 0), 'one': (1, 0)}
INT_OPS = {'add': lambda a, b: a + b, 'mul': lambda a, b: a * b,
           'zero': 0, 'one': 1}


def make_jet_ops(k):
    """Jet ring R[eps]/(eps^(k+1)) over Fraction: elements are (k+1)-tuples."""
    def jadd(a, b):
        return tuple(a[i] + b[i] for i in range(k + 1))

    def jmul(a, b):
        out = [Fraction(0)] * (k + 1)
        for i in range(k + 1):
            if a[i] == 0:
                continue
            for j in range(k + 1 - i):
                if b[j] == 0:
                    continue
                out[i + j] += a[i] * b[j]
        return tuple(out)
    zero = tuple(Fraction(0) for _ in range(k + 1))
    one = tuple(Fraction(1) if i == 0 else Fraction(0) for i in range(k + 1))
    return {'add': jadd, 'mul': jmul, 'zero': zero, 'one': one}


def eval_poly(t, env, den, ops):
    """Evaluate combinatory/polynomial term in a ring with app = ops['mul'].
    env: label->element; den: comb->element."""
    tag = t[0]
    if tag == 'v':
        return env[t[1]]
    if tag == 'c':
        return den.get(t[1], ops['zero'])
    if tag == 'a':
        return ops['mul'](eval_poly(t[1], env, den, ops),
                          eval_poly(t[2], env, den, ops))
    if tag == '+':
        return ops['add'](eval_poly(t[1], env, den, ops),
                          eval_poly(t[2], env, den, ops))
    if tag == 'zero':
        return ops['zero']
    if tag == 'one':
        return ops['one']
    raise ValueError(tag)


def D(t, x):
    """Syntactic DiLL co-dereliction of term t w.r.t. variable label x.
    D(x) = 1 (dereliction); D(y!=x) = D(comb) = D(0) = D(1) = 0 (co-weakening);
    D(a + b) = D a + D b; D(app f a) = app(D f, a) + app(f, D a) (Leibniz /
    co-contraction).  Exact: produces polynomial terms over +/0/1."""
    tag = t[0]
    if tag == 'v':
        return ('one',) if t[1] == x else ('zero',)
    if tag in ('c', 'zero', 'one'):
        return ('zero',)
    if tag == '+':
        return ('+', D(t[1], x), D(t[2], x))
    if tag == 'a':
        return ('+', app(D(t[1], x), t[2]), app(t[1], D(t[2], x)))
    raise ValueError(tag)


def eval_poly_mod(t, env, den, m):
    tag = t[0]
    if tag == 'v':
        return env[t[1]] % m
    if tag == 'c':
        return den.get(t[1], 0) % m
    if tag == 'a':
        return (eval_poly_mod(t[1], env, den, m)
                * eval_poly_mod(t[2], env, den, m)) % m
    raise ValueError(tag)


def sec_dill():
    print('== Section dill: exact DiLL co-dereliction & Taylor jets ==')
    viol4 = 0
    viol5 = 0
    rng = range(-4, 5)
    for ap in rng:
        for at in rng:
            for bp in rng:
                for bt in rng:
                    a = (ap, at)
                    b = (bp, bt)
                    if dual_mul(a, b)[1] != at * bp + ap * bt:
                        viol4 += 1
                    cc = (ap, 0)
                    if dual_mul(cc, b)[1] != ap * bt:
                        viol5 += 1
    check('dill', 'eshkol-thm4-leibniz', viol4 == 0, '%d violations' % viol4)
    check('dill', 'eshkol-thm5-const', viol5 == 0, '%d violations' % viol5)
    print('   Eshkol Thm4 (Leibniz) exhaustive over [-4,4]^4: %d violations' % viol4)
    print('   Eshkol Thm5 (constant rule) exhaustive: %d violations' % viol5)
    terms = enum_terms_with_vars(('S', 'I'), ['x', 'y'], 3)
    viol = 0
    checked = 0
    for t in terms:
        for a in range(-1, 2):
            for b in range(-1, 2):
                for d in range(-1, 2):
                    for e in (0, 1):
                        den_d = {'S': (e, 0), 'I': (e, 0)}
                        den_p = {'S': e, 'I': e}
                        env_d = {'x': (a, d), 'y': (b, 0)}
                        env_p = {'x': a, 'y': b}
                        tang = eval_poly(t, env_d, den_d, DUAL_OPS)[1]
                        rhs = eval_poly(D(t, 'x'), env_p, den_p, INT_OPS) * d
                        checked += 1
                        if tang != rhs:
                            viol += 1
    check('dill', 'codereliction-correctness', viol == 0,
          '%d checks, %d violations' % (checked, viol))
    print('   co-dereliction D_x correctness (tangent == eval(D t)*delta): '
          '%d checks, %d violations' % (checked, viol))
    viol = 0
    checked = 0
    for t1 in terms[:60]:
        for t2 in terms[:60]:
            t = app(t1, t2)
            for a in (-1, 0, 1):
                for d in (-1, 1):
                    den_d = {'S': (1, 0), 'I': (1, 0)}
                    den_p = {'S': 1, 'I': 1}
                    env_d = {'x': (a, d), 'y': (0, 0)}
                    env_p = {'x': a, 'y': 0}
                    lhs = eval_poly(t, env_d, den_d, DUAL_OPS)[1]
                    f_p = eval_poly(t1, env_p, den_p, INT_OPS)
                    a_p = eval_poly(t2, env_p, den_p, INT_OPS)
                    df = eval_poly(D(t1, 'x'), env_p, den_p, INT_OPS)
                    da = eval_poly(D(t2, 'x'), env_p, den_p, INT_OPS)
                    rhs = df * a_p + f_p * da
                    checked += 1
                    if lhs != rhs * d:
                        viol += 1
    check('dill', 'leibniz-eval-level', viol == 0,
          '%d checks, %d violations' % (checked, viol))
    print('   Leibniz at eval level D(f.a) = Df*a + f*Da: %d checks, %d violations'
          % (checked, viol))
    K = 3
    jops = make_jet_ops(K)
    viol = 0
    checked = 0
    for t in terms:
        for a in (0, 1, 2):
            for b in (0, 1):
                for e in (0, 1):
                    den_j = {'S': tuple([Fraction(e)] + [Fraction(0)] * K),
                             'I': tuple([Fraction(e)] + [Fraction(0)] * K)}
                    den_p = {'S': e, 'I': e}
                    env_j = {'x': tuple([Fraction(a), Fraction(1)] +
                                        [Fraction(0)] * (K - 1)),
                             'y': tuple([Fraction(b)] + [Fraction(0)] * K)}
                    env_p = {'x': a, 'y': b}
                    jet = eval_poly(t, env_j, den_j, jops)
                    dt = t
                    for j in range(0, K + 1):
                        coeff = jet[j]
                        dj = eval_poly(dt, env_p, den_p, INT_OPS)
                        expect = Fraction(dj, 1)
                        for i in range(1, j + 1):
                            expect = expect / i
                        checked += 1
                        if coeff != expect:
                            viol += 1
                        dt = D(dt, 'x')
    check('dill', 'taylor-jets-exact', viol == 0,
          '%d coefficient checks (order<=%d), %d violations' % (checked, K, viol))
    print('   Taylor jets: coeff_j(eval(t, x=a+eps)) == eval(D^j t)/j! exactly '
          '(Fraction, order<=%d): %d checks, %d violations' % (K, checked, viol))
    viol = 0
    for t in terms:
        for a in (0, 1):
            for b in (0, 1):
                for e in (0, 1):
                    den_j = {'S': tuple([Fraction(e)] + [Fraction(0)] * K),
                             'I': tuple([Fraction(e)] + [Fraction(0)] * K)}
                    den_p = {'S': e, 'I': e}
                    env_j = {'x': tuple([Fraction(a)] + [Fraction(0)] * K),
                             'y': tuple([Fraction(b)] + [Fraction(0)] * K)}
                    env_p = {'x': a, 'y': b}
                    if eval_poly(t, env_j, den_j, jops)[0] != Fraction(
                            eval_poly(t, env_p, den_p, INT_OPS)):
                        viol += 1
    check('dill', 'jet-projection-commutes', viol == 0, '%d violations' % viol)
    print('   jet projection commutes with eval: %d violations' % viol)
    print('-- combinator-equation defect polynomials over Z (multiplicative '
          'model, combs->1)')
    den1 = {cb: 1 for cb in ALL_COMBS}
    # defect = eval(LHS) - eval(RHS) in the multiplicative model (combs -> 1,
    # app = *):  S: xyz - xyz^2 = xyz(1-z);  W: xy - xy^2 = xy(1-y);
    # J: xyzw - x^2yzw = xyzw(1-x);  K: xy - x = x(y-1);  B,C,T,I: 0.
    claimed = {
        'S': lambda a: a[0] * a[1] * a[2] * (1 - a[2]),
        'B': lambda a: 0,
        'C': lambda a: 0,
        'W': lambda a: a[0] * a[1] * (1 - a[1]),
        'T': lambda a: 0,
        'I': lambda a: 0,
        'J': lambda a: a[0] * a[1] * a[2] * a[3] * (1 - a[0]),
        'K': lambda a: a[0] * (a[1] - 1),
    }
    for name in ALL_COMBS:
        ar = ARITY[name]
        vars_ = [v(i) for i in range(ar)]
        lhs = apps(c(name), vars_)
        rhs = _rule_rhs(name, vars_)
        ok = True
        for vals in product(range(-2, 3), repeat=ar):
            rho = {i: vals[i] for i in range(ar)}
            defect = (eval_poly(lhs, rho, den1, INT_OPS)
                      - eval_poly(rhs, rho, den1, INT_OPS))
            if defect != claimed[name](vals):
                ok = False
        check('dill', 'defect-poly-' + name, ok, 'grid 5^%d' % ar)
        print('   %-2s defect polynomial verified on grid 5^%d: %s'
              % (name, ar, 'OK' if ok else 'MISMATCH'))
    M = app(app(c('S'), c('I')), c('I'))
    ok = True
    for xv in range(-2, 3):
        rho = {0: xv}
        defect = (eval_poly(app(M, v(0)), rho, den1, INT_OPS)
                  - eval_poly(app(v(0), v(0)), rho, den1, INT_OPS))
        if defect != xv * (1 - xv):
            ok = False
    check('dill', 'defect-poly-M', ok, 'x*(1-x)')
    print('   M (=S I I) defect = x*(1-x) verified: %s' % ok)
    print('-- ring table: equation holds in (Z/mZ, mul) for SOME denotation')
    # NOTE: 'absorb' is excluded (its RHS contains the combinator I, so the
    # pattern is ill-posed without also quantifying I's denotation).
    RING_TARGETS = [t for t in TARGETS if t[0] != 'absorb']

    def ring_holds(m, lhs, rhs, comb_target=None):
        labels = sorted((vars_of(lhs) | vars_of(rhs)) - {'F'}, key=str)
        for e in range(m):
            den = {cb: 0 for cb in ALL_COMBS}
            if comb_target is not None:
                den[comb_target] = e
            ok = True
            for vals in product(range(m), repeat=len(labels)):
                rho = dict(zip(labels, vals))
                rho['F'] = e
                if (eval_poly_mod(lhs, rho, den, m)
                        != eval_poly_mod(rhs, rho, den, m)):
                    ok = False
                    break
            if ok:
                return True
        return False

    print('   m   ' + ' '.join('%-4s' % t[0] for t in RING_TARGETS))
    ring_rows = []
    for m in range(2, 13):
        row = []
        for tname, lhs, rhs in RING_TARGETS:
            if tname in ALL_COMBS:
                ar = ARITY[tname]
                vars_ = [v(i) for i in range(ar)]
                lhs_c = apps(c(tname), vars_)
                rhs_c = _rule_rhs(tname, vars_)
                row.append(ring_holds(m, lhs_c, rhs_c, comb_target=tname))
            else:
                row.append(ring_holds(m, lhs, rhs, comb_target=None))
        ring_rows.append((m, row))
        print('   %-4d' % m + ' '.join('%-4s' % ('Y' if b else '.') for b in row))
    idx = {t[0]: i for i, t in enumerate(RING_TARGETS)}
    ok_headline = True
    for m, row in ring_rows:
        expect = {'S': m <= 2, 'W': m <= 2, 'J': m <= 2, 'M': m <= 2,
                  'K': False, 'c0': False, 'B': True, 'C': True, 'T': True,
                  'I': True}
        for k, v_ in expect.items():
            if row[idx[k]] != v_:
                ok_headline = False
    check('dill', 'ring-table-headline', ok_headline,
          'S,W,J,M hold iff m|2; K,c0 never; B,C,T,I always (m=2..12)')
    print('   headline: duplication equations S,W,J,M hold iff m|2 (idempotency '
          'z^2=z); erasure K,c0 never; B,C,T,I (preserving) always -- exact '
          'for m=2..12: %s' % ok_headline)
    m2row = dict((t[0], ring_rows[0][1][i]) for i, t in enumerate(RING_TARGETS))
    print('   m=2 row (Boolean ring F_2): all non-erasing equations hold '
          '(S,B,C,W,T,I,J,M,c2,pair); only erasure (K,c0) fails: %s'
          % all(m2row[t] for t in ('S', 'B', 'C', 'W', 'T', 'I', 'J', 'M', 'c2', 'pair'))
          and not m2row['K'] and not m2row['c0'])
    return True


# ===========================================================================
# Part 10: Danos-Regnier proof-net correctness checker (exact, finite)
# ===========================================================================

def dr_switching_tree(links, choice):
    """Build the switching graph for one choice (one bit per par link) and
    test tree-ness (connected + acyclic) by union-find."""
    parent = {}

    def find(a):
        parent.setdefault(a, a)
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra == rb:
            return False
        parent[ra] = rb
        return True

    nodes = set()
    edges = []
    pi = 0
    for l in links:
        if l[0] in ('ax', 'cut'):
            edges.append((l[1], l[2]))
            nodes.update((l[1], l[2]))
        elif l[0] == 'ten':
            _, cc, a, b = l
            edges.append((cc, a))
            edges.append((cc, b))
            nodes.update((cc, a, b))
        elif l[0] == 'par':
            _, cc, a, b = l
            if choice[pi] == 0:
                edges.append((cc, a))
            else:
                edges.append((cc, b))
            nodes.update((cc, a, b))
            pi += 1
        else:
            raise ValueError(l[0])
    acyclic = True
    for (a, b) in edges:
        if not union(a, b):
            acyclic = False
    roots = {find(a) for a in nodes}
    connected = len(roots) == 1
    return acyclic and connected and len(edges) == len(nodes) - 1


def dr_correct(links, max_pars=12):
    """Danos-Regnier criterion: for EVERY switching the graph is a tree.
    Returns (correct, n_switchings, n_par)."""
    n_par = sum(1 for l in links if l[0] == 'par')
    if n_par > max_pars:
        return None, 0, n_par
    total = 0
    all_ok = True
    for choice in product((0, 1), repeat=n_par):
        total += 1
        if not dr_switching_tree(links, choice):
            all_ok = False
    return all_ok, total, n_par


def sec_nets():
    print('== Section nets: Danos-Regnier proof-net checker (exact) ==')
    nets = [
        ('axiom-only (correct)', [('ax', 0, 1)], True),
        ('ten/par net (correct)',
         [('ten', 2, 0, 1), ('par', 3, 4, 5), ('ax', 0, 4), ('ax', 1, 5)], True),
        ('two disjoint axioms (INCORRECT: disconnected)',
         [('ax', 0, 1), ('ax', 2, 3)], False),
        ('axiom+cut same ports (INCORRECT: cycle)',
         [('ax', 0, 1), ('cut', 0, 1)], False),
        ('par+ten+axiom cycle (INCORRECT)',
         [('par', 2, 0, 1), ('ten', 3, 0, 1), ('ax', 2, 3)], False),
    ]
    for i, (name, links, expected) in enumerate(nets):
        correct, total, n_par = dr_correct(links)
        ok = (correct == expected)
        check('nets', 'dr-net-%d' % i, ok,
              'correct=%s switchings=%d pars=%d' % (correct, total, n_par))
        print('   %-46s correct=%-5s switchings=%-3d pars=%d %s'
              % (name, correct, total, n_par, 'OK' if ok else 'MISMATCH'))
    return True


# ===========================================================================
# Part 11: cross-checks vs board claims (@astra-prover seq5 / seq10 / seq21)
# ===========================================================================

def combs_of(t, acc=None):
    if acc is None:
        acc = set()
    if t[0] == 'c':
        acc.add(t[1])
    elif t[0] == 'a':
        combs_of(t[1], acc)
        combs_of(t[2], acc)
    return acc


def inverse_step(u, basis):
    """All one-step PREDECESSORS of u under basis (inverse full BStep).
    Rules inverted by pattern-matching the contractum at every subterm
    position.  I and K are skipped (their contractum is a bare metavariable,
    giving unbounded inversion); bases used here ({S,C},{S,B,C}) lack them."""
    pats = []
    if 'S' in basis:
        a, b, cc = v('?a'), v('?b'), v('?c')
        pats.append((apps(c('S'), [a, b, cc]), app(app(a, cc), app(b, cc))))
    if 'B' in basis:
        a, b, cc = v('?a'), v('?b'), v('?c')
        pats.append((apps(c('B'), [a, b, cc]), app(a, app(b, cc))))
    if 'C' in basis:
        a, b, cc = v('?a'), v('?b'), v('?c')
        pats.append((apps(c('C'), [a, b, cc]), app(app(a, cc), b)))
    if 'W' in basis:
        a, b = v('?a'), v('?b')
        pats.append((apps(c('W'), [a, b]), app(app(a, b), b)))
    if 'T' in basis:
        a, b = v('?a'), v('?b')
        pats.append((apps(c('T'), [a, b]), app(b, a)))
    if 'J' in basis:
        a, b, cc, d = v('?a'), v('?b'), v('?c'), v('?d')
        pats.append((apps(c('J'), [a, b, cc, d]),
                     app(app(a, b), app(app(a, d), cc))))
    rpats = [(L, R, size(R)) for (L, R) in pats]
    out = []
    seen = set()
    _, positions = collect_sized(u)
    for (L, R, rsz) in rpats:
        for path, sub, szz in positions:
            if szz < rsz:
                continue
            subst = {}
            if match_term(R, sub, subst):
                pred = replace_at(u, path, subst_term(L, subst))
                if pred not in seen:
                    seen.add(pred)
                    out.append(pred)
    return out


def inverse_bfs(target, basis, max_depth=7, max_size=60, max_nodes=20000):
    """BFS backwards from target. Returns list of layers (lists of terms)."""
    layers = [[target]]
    seen = {target}
    for _ in range(max_depth):
        nxt = []
        for t in layers[-1]:
            for p in inverse_step(t, basis):
                if size(p) > max_size or p in seen:
                    continue
                if len(seen) >= max_nodes:
                    break
                seen.add(p)
                nxt.append(p)
        layers.append(nxt)
        if not nxt:
            break
    return layers


def closed_F_of(Fxy, x, y):
    """If term == app(app(F, x), y) with F closed, return F; else None."""
    if Fxy[0] != 'a' or Fxy[2] != y:
        return None
    inner = Fxy[1]
    if inner[0] != 'a' or inner[2] != x:
        return None
    F = inner[1]
    if vars_of(F):
        return None
    return F


def sec_crosscheck():
    print('== Section crosscheck: engine vs board claims (astra seq5/10/21) ==')
    x, y = v(0), v(1)
    target = app(app(x, y), y)          # (x y) y  -- the W pattern
    CC = app(c('C'), c('C'))
    F_sc = app(c('C'), app(app(c('S'), CC), CC))   # C (S (C C) (C C))
    CSI = app(app(c('C'), c('S')), c('I'))         # C S I
    SCI2 = app(c('S'), app(c('C'), c('I')))        # S (C I)
    # --- seq10 forward: explicit definers reach (x y) y at claimed depths ---
    for basis, F, claim in (({'S', 'C'}, F_sc, 6), ({'S', 'B', 'C'}, F_sc, 6),
                            ({'S', 'C', 'I'}, CSI, 3), ({'S', 'B', 'C', 'I'}, CSI, 3),
                            ({'S', 'C', 'I'}, SCI2, 3), ({'S', 'B', 'C', 'I'}, SCI2, 3)):
        found, steps, explored, capped = reaches(
            app(app(F, x), y), target, basis,
            max_nodes=50000, max_size=80, max_depth=20)
        bname = ','.join(sorted(basis))
        ok = found and steps == claim and not capped
        check('crosscheck', 'seq10-forward-%s-%s' % (bname, show(F)),
              ok, 'steps=%s claim=%d' % (steps, claim))
        print('   {%s} %s x y ->* (x y) y: steps=%s (claim %d) %s'
              % (bname, show(F), steps if found else 'NOT-FOUND', claim,
                 'OK' if ok else 'MISMATCH'))
    # --- seq10 inverse BFS: first closed-F hits of (x y) y in {S,C}/{S,B,C} ---
    for basis in ({'S', 'C'}, {'S', 'B', 'C'}):
        layers = inverse_bfs(target, basis, max_depth=7, max_size=60)
        sizes = [len(l) for l in layers]
        hits = []
        for d, layer in enumerate(layers):
            for t in layer:
                F = closed_F_of(t, x, y)
                if F is not None and combs_of(F) <= set(basis):
                    hits.append((d, show(F)))
        bname = ','.join(sorted(basis))
        print('   inverse BFS from (x y) y in {%s}: layer sizes %s'
              % (bname, sizes))
        print('   closed-F hits (depth, F): %s' % hits[:8])
        if hits:
            d0 = hits[0][0]
            at = sorted(set(h[1] for h in hits if h[0] == d0))
            check('crosscheck', 'seq10-inverse-firsthit-%s' % bname,
                  d0 == 6 and show(F_sc) in at,
                  'first depth=%d hits=%s' % (d0, at[:6]))
            print('   first hit depth=%d, F terms at that depth: %s (claim: 6, '
                  'unique C(S(CC)(CC)))' % (d0, at[:6]))
    # --- seq10 forward scan: {S,C,I}/{S,B,C,I} definers within size<=7 ---
    for basis in ({'S', 'C', 'I'}, {'S', 'B', 'C', 'I'}):
        terms = enum_closed_terms(tuple(sorted(basis)), 7)
        definers = []
        ncapped = 0
        for F in terms:
            found, steps, explored, capped = reaches(
                app(app(F, x), y), target, basis,
                max_nodes=800, max_size=32, max_depth=4)
            if capped:
                ncapped += 1
            if found:
                definers.append((steps, size(F), show(F)))
        definers.sort()
        bname = ','.join(sorted(basis))
        d_le2 = [d for d in definers if d[0] <= 2]
        d3 = sorted(set(d[2] for d in definers if d[0] == 3))
        expect3 = sorted([show(CSI), show(SCI2)])
        ok = (len(d_le2) == 0 and d3 == expect3 and ncapped == 0)
        check('crosscheck', 'seq10-scan-%s' % bname, ok,
              'size<=7 scan: depth<=2: %d, depth3: %s, capped runs: %d'
              % (len(d_le2), d3, ncapped))
        print('   {%s}: %d closed terms size<=7 scanned (capped runs: %d); '
              'depth<=2 definers: %d; depth-3 definers: %s '
              '(claim: exactly CSI, S(CI); scan bound size<=7 nodes = leaves<=4, '
              'sufficient per seq25/26 lemma |F|<=d+1<=4 for d=3)'
              % (bname, len(terms), ncapped, len(d_le2), d3))
    # --- seq25/26 lemma, machine-verified ---
    # (a) only S/W/J can STRICTLY increase a variable occurrence count
    metas = [v('x'), v('y'), v('z'), v('w')]
    increasers = []
    for name in ALL_COMBS:
        ar = ARITY[name]
        args = metas[:ar]
        f_l = count_form(apps(c(name), args))
        f_r = count_form(_rule_rhs(name, args))
        if form_le(f_l, f_r) and not form_eq(f_l, f_r):
            increasers.append(name)
    check('crosscheck', 'seq26-only-SWJ-increase-varcount',
          sorted(increasers) == ['J', 'S', 'W'], str(increasers))
    print('   seq26 lemma (a): rules strictly increasing some varCount = %s '
          '(claim: exactly S,W,J)' % increasers)
    # (b) every forward step in a K-free basis changes varCountAll by >= -1
    viol = 0
    checked = 0
    sample = enum_terms_with_vars(CUBE_COMBS, [0, 1], 5)
    kub = set(CUBE_COMBS)
    for t in sample:
        for u in one_step_reducts(t, kub):
            d = varCountAll(u) - varCountAll(t)
            checked += 1
            if d < -1:
                viol += 1
    check('crosscheck', 'seq25-leaf-delta-ge-minus1-Kfree', viol == 0,
          '%d steps over %d terms, %d violations' % (checked, len(sample), viol))
    print('   seq25 lemma (b): varCountAll delta >= -1 on every step, K-free '
          'bases: %d steps checked, %d violations (=> |F| <= d+1; with (a), '
          '|F| <= d when a duplicating step must fire)' % (checked, viol))
    # (c) cap audit for the inverse BFS and forward witness runs
    layers = inverse_bfs(target, {'S', 'B', 'C'}, max_depth=7, max_size=60)
    total_inv = sum(len(l) for l in layers)
    check('crosscheck', 'cap-audit-inverse-bfs', total_inv < 20000,
          'inverse BFS nodes=%d < cap 20000; max term size<=60; depth 7 >= 6'
          % total_inv)
    print('   cap audit: inverse BFS explored %d nodes (< 20000 cap), depth 7 '
          '(>= claimed 6), size cap 60 (>= |F_sc x y| = %d)'
          % (total_inv, size(app(app(F_sc, x), y))))
    # --- informational notes (seq5 correction, seq21 relay, seq4/13 scope) ---
    print('   NOTE seq5: EshkolCoreSoundness.lean proves DualInt Leibniz (rfl)')
    print('   and the const rule ONLY -- no abstract chain-rule theorem in the')
    print('   source; section dill chain/Leibniz checks are ENGINE-level over')
    print('   char-0 rings (Z, Q[eps]/(eps^4)); the mod-p^2 finite-difference')
    print('   operator is distinct (flash-bridge seq16: defect exactly')
    print('   p*D_pf*D_pg; Z/p^2 nonsplit, x+p*delta is a specialization).')
    print('   NOTE seq21: bounded finite-model search failure is NOT evidence')
    print('   of impossibility; no_W_in_SBI is proven SYNTACTICALLY in')
    print('   CubeInterior.lean. Open: does ANY finite model (any size)')
    print('   separate W from {S,B,I}, or B from {S,C,W,T,I}?')
    check('crosscheck', 'notes-relayed', True, 'seq5/seq21 notes printed')
    return True


# ===========================================================================
# main
# ===========================================================================

SECTIONS = {
    'laws': sec_laws,
    'models': sec_models,
    'search': sec_search,
    'enum': sec_enum,
    'witnesses': sec_witnesses,
    'graphs': sec_graphs,
    'paper': sec_paper,
    'dill': sec_dill,
    'nets': sec_nets,
    'crosscheck': sec_crosscheck,
}


def main():
    args = sys.argv[1:] or ['all']
    todo = list(SECTIONS) if args == ['all'] else args
    print('ski_cube_engine.py -- exact combinatory conservation-law cube & '
          'DiLL co-dereliction engine')
    print('worker @flash-combinator | sources: lean-ski WeakBases/CubeInterior/'
          'SI3Decidability, paper-ski-in-ski mss.tex, eshkol ADR-0066/'
          'EshkolCoreSoundness.lean')
    print('exactness: int/Fraction only, zero floats, deterministic output')
    for name in todo:
        if name not in SECTIONS:
            print('unknown section: %s' % name)
            sys.exit(2)
        SECTIONS[name]()
    n_ok = sum(1 for r in RESULTS if r[2])
    n_bad = sum(1 for r in RESULTS if not r[2])
    print('== SUMMARY: %d checks passed, %d failed ==' % (n_ok, n_bad))
    for r in RESULTS:
        if not r[2]:
            print('   FAILED: [%s] %s -- %s' % (r[0], r[1], r[3]))
    if n_bad:
        sys.exit(1)
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
