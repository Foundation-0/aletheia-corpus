from pathlib import Path
p=Path('bloch.py')
s=p.read_text().replace('axis, nk=6):','axis, nk=6, witness=False):')
s=s.replace('        if gamma > 0:', '        location = (axis, 0., 0.)\n        if gamma > 0:')
s=s.replace('if mu > 0:\n                    best = min(best, 1 / mu)','''if mu > 0 and 1/mu < best:
                    best, location = 1/mu, (axis, x, y)
        if witness:
            return best * abs(e[axis]), location''')
p.write_text(s)
p=Path('run_all.py')
s=p.read_text().replace('    return dict(key=', '''    coarse, phase = min(F2.buckling_strain(a, 6, True) for a in (0, 1))
    fine, phase_fine = min(F3.buckling_strain(a, 12, True) for a in (0, 1))
    return dict(key=''')
s=s.replace('''buckling=min(F2.buckling_strain(0), F2.buckling_strain(1)),
                buckling_refined=min(F3.buckling_strain(0, 12), F3.buckling_strain(1, 12)))''','''buckling=coarse, phase=phase, buckling_refined=fine, phase_refined=phase_fine)''')
s=s.replace('def task_K(name, rho, R, tip, jitter, missing, seed):','def task_K(name, rho, R, tip, jitter, missing, seed, rim=1.01):').replace('jitter=jitter, missing=missing, seed=seed)','jitter=jitter, missing=missing, seed=seed, rim_width=rim)')
s=s.replace('def worst(','''def task_grip(name, exe):
    rule, _, _, _, _, t = setup(name, .1)
    L = 1/.0296
    g = geom.specimen(rule, L, 8, 8, t*L)
    values = []
    for free, strain in [(False, .0005), (False, .00001), (True, .00001)]:
        ctl = (strain, strain, strain, strain, 0., 1e-9, 100)
        text = geom.solver_input(g, "tension", DUCTILE["tension"], ctl, 3, free_rotation=free)
        h, failed = geom.run(text, exe)
        if failed or h[-1, 2] or h[-1, 4] > 1e-18:
            raise RuntimeError("nonelastic grip test")
        values.append(geom.summary(h, g, .1, .004)["E"])
    return values


def worst(''')
s=s.replace('        with mp.get_context', '''        jobs += [('task_grip', n, exe) for n in five]
        jobs += [('task_K', n, .1, 6., 0, 0., 0., 0, rim) for n in five for rim in (1.01, 2.01)]
        with mp.get_context''')
s=s.replace('        data = dict(cells=', '''        grips = {n: out[('task_grip', n, exe)] for n in five}
        patches = {n: [out[('task_K', n, .1, 6., 0, 0., 0., 0, rim)] for rim in (1.01, 2.01)] for n in five}
        data = dict(grips=grips, patches=patches, cells=''')
p.write_text(s)
p=Path('geom.py')
s=p.read_text().replace('ctl, ne):','ctl, ne, free_rotation=False):').replace('1 if s < 0 else 0','int(s < 0 and not free_rotation)')
p.write_text(s)
p=Path('lattice_solver.cpp')
s=p.read_text().replace('if (!isfinite(v))','if (!isfinite(v) || abs(v)>1e100)').replace('double x0 = 1e300','double x0 = 1e300')
s=s.replace('if (!(e.t > 0)', 'if (!(e.t > 0)')
s=s.replace('    for (int k = 3 * i;', '    if(abs(X[2*i])>1e100 || abs(X[2*i+1])>1e100)return 1;\n    for (int k = 3 * i;')
p.write_text(s)
