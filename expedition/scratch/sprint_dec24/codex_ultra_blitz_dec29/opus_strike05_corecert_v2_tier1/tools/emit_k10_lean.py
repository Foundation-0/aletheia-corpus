"""Emit the pure-Init Lean module for K-10 (Landau Tier-1) from META-01 witness data.

Usage: python3 -I -B emit_k10_lean.py <out.lean>
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import landau_data  # noqa: E402


def main(out):
    W, segs, switch, lines, act, knots = landau_data.build()
    here = os.path.dirname(os.path.abspath(__file__))
    head = open(os.path.join(here, 'k10_head.lean')).read()
    tail = open(os.path.join(here, 'k10_tail.lean')).read()
    L = ['/-! ## META-01 dual data (atoms `(X, w)`: `x = X / 2^50`, mass `w / C`) -/']
    meas = [i for i in switch if segs[i][1] is not None]
    for i in meas:
        c = segs[i][1]
        atoms = ', '.join(f'({X}, {w})' for X, w in c['atoms'])
        L.append(f'def line{i} : LineCert := ⟨{c["d"]}, {c["cap"]}, [{atoms}]⟩')
    L.append('def measureLines : List LineCert := [' + ', '.join(f'line{i}' for i in meas) + ']')
    L.append('/-- Rational `x`-knots `n / m` (96-bit denominators) at the switch points. -/')
    L.append('def knots : List (Int × Int) := [' + ', '.join(f'({k.numerator}, {k.denominator})' for k in knots) + ']')
    L.append('')
    for i in meas:
        d = segs[i][1]['d']
        L.append(f'/-- Moment caps `M_k ≤ 1`, `2 ≤ k ≤ {d}`, and `D > 0` for line {i}. -/')
        L.append(f'theorem line{i}_ok : lineOK line{i} = true := by decide +kernel')
    L.append('')
    L.append('theorem lines_ok : ∀ ℓ ∈ measureLines, lineOK ℓ = true := by')
    L.append('  intro ℓ hℓ')
    L.append('  simp only [measureLines, List.mem_cons, List.not_mem_nil, or_false] at hℓ')
    L.append('  rcases hℓ with ' + ' | '.join('rfl' for _ in meas))
    L.append('  ' + ('\n  '.join(f'· exact line{i}_ok' for i in meas)))
    open(out, 'w').write(head + '\n'.join(L) + '\n' + tail)


if __name__ == '__main__':
    main(sys.argv[1])
