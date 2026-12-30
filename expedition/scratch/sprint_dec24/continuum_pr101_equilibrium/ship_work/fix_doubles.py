from pathlib import Path
root = Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work/continuum_draft/studies/entropic-madelung-equilibrium/analysis')
for name in ('REPORT.md', 'LEAN4_BLUEPRINT.md'):
    p = root / name
    text = p.read_text()
    text = text.replace('- - ', '- ')
    if name == 'REPORT.md':
        a = '- The metric equation is derived in general and checked by machine in cosmological and static spherical geometries.\n'
        a += '- The vortex theorem is a test-field statement; no solution with `rho` nonzero and back-reaction is found or excluded.\n'
        a += '- The three-block results are the provisional linear stability of flat space and Kerr background facts; no rotating solution of that theory is studied.\n'
        a += '- Gravity from Entropy, the regular black hole papers, Sarnak, and Peckner were read in the parts cited, not in full.'
        b = a.replace('.\n- ', '.\n\n- ')
        assert a in text
        text = text.replace(a, b)
    p.write_text(text)
print('fixed')
