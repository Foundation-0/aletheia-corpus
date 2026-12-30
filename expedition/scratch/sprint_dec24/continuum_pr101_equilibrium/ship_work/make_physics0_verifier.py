from pathlib import Path

base = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work')
src = base / 'continuum_draft/studies/entropic-madelung-equilibrium/analysis/verify_entropic_madelung.py'
out = base / 'physics0_draft/studies/finite-resolution-equilibrium/verify_finite_resolution_equilibrium.py'
out.parent.mkdir(parents=True, exist_ok=True)
lines = src.read_text().splitlines(keepends=True)
head = '''#!/usr/bin/env python3
"""Exact checks for finite-resolution entropy, memory identities and equilibrium obstructions.

SymPy and exact rational arithmetic; no floating point and no bare assert
statements. Run: python -I -B verify_finite_resolution_equilibrium.py
Output is deterministic. A failed check raises in every interpreter mode.
"""
'''
body = ''.join(lines[8:35]) + ''.join(lines[420:717])
body += '''
SECTIONS = {"entropy": sec_entropy, "arrow": sec_arrow, "current": sec_current,
            "generic": sec_generic, "squarefree": sec_squarefree}

if __name__ == "__main__":
    names = sys.argv[1:] or list(SECTIONS)
    for nm in names:
        SECTIONS[nm]()
    body = "\\n".join(LINES)
    print(body)
    print("TOTAL %d checks passed" % len(LINES))
    print("DIGEST " + hashlib.sha256(body.encode()).hexdigest())
'''
out.write_text(head + body)
print('WROTE', out, len((head + body).splitlines()), 'lines')
