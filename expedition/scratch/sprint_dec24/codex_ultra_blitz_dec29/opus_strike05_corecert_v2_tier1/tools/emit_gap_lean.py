"""Emit the pure-Init Lean module `CoreCertKernelV2/GapRows.lean` from the exact gap SLP.

Every literal is produced by the Python mirror of the Lean list-polynomial functions in
`gap_slp.py`; the Lean kernel recomputes each step independently with `decide +kernel`.
Usage: python3 -I -B emit_gap_lean.py <out.lean>
"""
import os
import sys

sys.setrecursionlimit(10000)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gap_slp  # noqa: E402

PRIM_VAL = {'q': 'x', 'z': 'y', 'one': '1', 'two': '2', 'three': '3', 'four': '4', 'mtwo': '-2'}
ATOMS = ['A', 'b', 'a', 'v', 'f', 'J1', 'J5', 'J9', 'W']
H_TOP = ['H0', 'H1', 'H2']
CC_TOP = ['cc', 'cc2']
G_TOP = ['Gu']


def lit(v):
    return '[' + ', '.join('[' + ', '.join(str(x) for x in r) + ']' for r in v) + ']'


def main(out):
    s = gap_slp.build()
    steps = {nm: (k, args) for nm, k, args, _ in s.steps}
    order = [nm for nm, *_ in s.steps]
    L = []
    w = L.append
    for nm in order:
        w(f'def L.{nm} : P2 := {lit(s.vals[nm])}')
    w('')
    for nm in order:
        k, args = steps[nm]
        if k == 'prim':
            continue
        if k in ('add', 'sub', 'mul'):
            fn = {'add': 'add2', 'sub': 'sub2', 'mul': 'mul2'}[k]
            lhs = f'norm2 ({fn} L.{args[0]} L.{args[1]})'
        elif k == 'spread':
            lhs = f'norm2 (spread2 {args[0]} L.{args[1]})'
        elif k == 'shiftx':
            lhs = f'norm2 (shiftx {args[0]} L.{args[1]})'
        elif k == 'shifty':
            lhs = f'norm2 (shifty {args[0]} L.{args[1]})'
        w(f'theorem s_{nm} : {lhs} = L.{nm} := by decide +kernel')
    w('')
    w('section Eval')
    w('variable {R : Type} [CommRing R]')
    w('attribute [local instance] Semiring.natCast Ring.intCast')
    w('')
    for nm in order:
        k, args = steps[nm]
        if k == 'prim':
            w(f'theorem e_{nm} (x y : R) : ev2 x y L.{nm} = {PRIM_VAL[nm]} := by')
            w(f'  rw [L.{nm}]; simp only [ev2, ev1]; grind')
            continue
        if k in ('add', 'sub', 'mul'):
            o = {'add': '+', 'sub': '-', 'mul': '*'}[k]
            ev = {'add': 'ev2_add', 'sub': 'ev2_sub', 'mul': 'ev2_mul'}[k]
            w(f'theorem e_{nm} (x y : R) : ev2 x y L.{nm} = ev2 x y L.{args[0]} {o} ev2 x y L.{args[1]} := by')
            w(f'  rw [← s_{nm}, ev2_norm, {ev}]')
        elif k == 'spread':
            w(f'theorem e_{nm} (x y : R) : ev2 x y L.{nm} = y ^ {args[0]} * ev2 x (y ^ 2) L.{args[1]} := by')
            w(f'  rw [← s_{nm}, ev2_norm, ev2_spread]')
        elif k == 'shiftx':
            w(f'theorem e_{nm} (x y : R) : ev2 x y L.{nm} = ev2 (x + (({args[0]} : Int) : R)) y L.{args[1]} := by')
            w(f'  rw [← s_{nm}, ev2_norm, ev2_shiftx]')
        elif k == 'shifty':
            w(f'theorem e_{nm} (x y : R) : ev2 x y L.{nm} = ev2 x (y + (({args[0]} : Int) : R)) L.{args[1]} := by')
            w(f'  rw [← s_{nm}, ev2_norm, ev2_shifty]')

    def reach(top, stop):
        """Nodes reachable from `top` without descending below `stop`, in top-down order."""
        seen, out_ = set(), []
        def dfs(n):
            if n in seen:
                return
            seen.add(n)
            k, args = steps[n]
            if n in stop or k == 'prim':
                return
            for a in args:
                if isinstance(a, str):
                    dfs(a)
        for t in top:
            dfs(t)
        # top-down: a node is rewritten after all its parents; use reverse creation order
        return [n for n in reversed(order) if n in seen]

    def rw_chain(nodes, stop):
        return ', '.join(f'e_{n}' for n in nodes)

    w('')
    w('/-- Each atom literal evaluates to its named polynomial. -/')
    atom_rhs = {
        'A': 'famA x y', 'b': 'famb x y', 'a': 'fama x y', 'v': 'famv x y', 'f': 'famf x y',
        'J1': 'famJ x (x * y)', 'J5': 'famJ x (x ^ 5 * y ^ 2)', 'J9': 'famJ x (x ^ 9 * y ^ 3)',
        'W': 'famW x y',
    }
    for at in ATOMS:
        nodes = reach([at], set())
        w(f'theorem atom_{at} (x y : R) : ev2 x y L.{at} = {atom_rhs[at]} := by')
        w(f'  rw [{rw_chain(nodes, set())}]')
        unf = {'J1': 'famJ', 'J5': 'famJ', 'J9': 'famJ', 'W': 'famW famv'}.get(at, 'fam' + at)
        w(f'  unfold {unf}; grind')
    nodes = reach(['cc'], set())
    w('theorem atom_cc (x y : R) : ev2 x y L.cc = famc x := by')
    w(f'  rw [{rw_chain(nodes, set())}]')
    w('  unfold famc; grind')
    w('theorem atom_cc2 (x y : R) : ev2 x y L.cc2 = famc x * famc x := by')
    w('  rw [e_cc2, atom_cc]')
    hnodes = reach(H_TOP, set(ATOMS))
    hnodes_rw = [n for n in hnodes if n not in ATOMS]
    w('')
    w('/-- The `t`-expansion of the META-01 polynomial `H`, certified coefficientwise. -/')
    w('theorem H_expand (x y t : R) :')
    w('    famH x y t = ev2 x y L.H0 + ev2 x y L.H1 * t + ev2 x y L.H2 * t ^ 2 := by')
    w(f'  rw [{rw_chain(hnodes_rw, set())}]')
    w('  rw [' + ', '.join(f'atom_{a}' for a in ATOMS if a in hnodes) + ']')
    w('  unfold famH')
    w('  generalize famA x y = A at *; generalize famb x y = b at *; generalize fama x y = a at *')
    w('  generalize famv x y = v at *; generalize famf x y = f at *; generalize famW x y = W at *')
    w('  generalize famJ x (x * y) = J1 at *; generalize famJ x (x ^ 5 * y ^ 2) = J5 at *')
    w('  generalize famJ x (x ^ 9 * y ^ 3) = J9 at *')
    w('  grind')
    gnodes = reach(G_TOP, set(H_TOP + CC_TOP))
    gnodes_rw = [n for n in gnodes if n not in H_TOP + CC_TOP]
    w('')
    w('/-- The unshifted family polynomial `G(q, y) = -2 H(q, y², c(q) y³)` as a literal. -/')
    w('theorem G_literal (x y : R) : famG x y = ev2 x y L.Gu := by')
    w(f'  rw [{rw_chain(gnodes_rw, set())}, atom_cc, atom_cc2, famG, H_expand]')
    w('  generalize ev2 x (y ^ 2) L.H0 = h0; generalize ev2 x (y ^ 2) L.H1 = h1')
    w('  generalize ev2 x (y ^ 2) L.H2 = h2; generalize famc x = c')
    w('  grind')
    w('end Eval')
    here = os.path.dirname(os.path.abspath(__file__))
    head = open(os.path.join(here, 'gap_head.lean')).read()
    tail = open(os.path.join(here, 'gap_tail.lean')).read()
    open(out, 'w').write(head + '\n'.join(L) + '\n' + tail)


if __name__ == '__main__':
    main(sys.argv[1])
