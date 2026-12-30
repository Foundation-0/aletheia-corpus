from pathlib import Path

base = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work')
src = base / 'continuum_draft/studies/entropic-madelung-equilibrium/analysis/verify_entropic_madelung.py'
out = base / 'gravity_draft/studies/log-curvature-vacuum-stability/verify_gravity_obstructions.py'
lines = src.read_text().splitlines(keepends=True)
head = '''#!/usr/bin/env python3
"""Exact checks for log-curvature vacuum stability and Kerr obstructions.

SymPy and exact rational arithmetic; no floating point and no bare assert
statements. Run: python -I -B verify_gravity_obstructions.py
Output is deterministic. A failed check raises in every interpreter mode.
A check named "control: ..." confirms that a WRONG formula is rejected.
"""
'''
body = ''.join(lines[8:420]) + ''.join(lines[719:731])
old_sections = ('SECTIONS = {"aux": sec_aux, "cone": sec_cone, "flrw": sec_flrw, "sph": sec_sph, "madelung": sec_madelung,\n'
                '            "linear": sec_linear, "horizon": sec_horizon, "kerr": sec_kerr, "entropy": sec_entropy,\n'
                '            "arrow": sec_arrow, "current": sec_current, "generic": sec_generic, "squarefree": sec_squarefree}')
new_sections = ('SECTIONS = {"aux": sec_aux, "cone": sec_cone, "flrw": sec_flrw, "sph": sec_sph,\n'
                '            "madelung": sec_madelung, "linear": sec_linear, "horizon": sec_horizon, "kerr": sec_kerr}')
assert old_sections in body
body = body.replace(old_sections, new_sections)
out.write_text(head + body)
print('WROTE', out, len((head + body).splitlines()), 'lines')
