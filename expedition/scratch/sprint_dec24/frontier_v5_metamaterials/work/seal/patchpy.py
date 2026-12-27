from pathlib import Path
p=Path('geom.py')
s=p.read_text().replace('import math\n','').replace('tension or compression between clamped grips','tension or compression with fixed grip heights, joint rotations and one x anchor per grip')
s=s.replace('    P, H, st, tol =', '''    if mode not in ('tension', 'compression') or type(ne) is not int or ne < 1:
        raise ValueError("invalid load mode or subdivision")
    P, H, st, tol =''')
s=s.replace('timeout=50','timeout=200').replace('    return h, any(x.startswith(\'FAIL\') for x in r.stdout.splitlines())', '''    if len(h) < 2 or not np.isfinite(h).all() or np.any(np.diff(h[:, 0]) < 0):
        raise RuntimeError("invalid load history")
    # Inspect the returned grip displacements, including the interior grip nodes.
    lines = r.stdout.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("STATE end "))
    count = int(lines[start].split()[-1])
    if count != int(text.splitlines()[2].split()[0]):
        raise RuntimeError("node count changed")
    for row, disp in zip(text.splitlines()[3:3+count], lines[start+1:start+1+count], strict=True):
        fields = row.split()
        for fixed, coeff, actual in zip(fields[2:5], fields[5:8], disp.split(), strict=True):
            if int(fixed) and not np.isclose(float(actual), float(coeff)*h[-1, 0], atol=1e-9, rtol=1e-8):
                raise RuntimeError("prescribed grip moved")
    return h, any(x.startswith('FAIL') for x in lines)''')
s=s.replace('ledger=float((work - book) / work))','''ledger=float((work - book) / work), unchecked_stability=int(np.count_nonzero(h[:, 9] == 0)),
                max_residual=float(h[:, 7].max()), first_increment=float(h[1, 0]))''')
p.write_text(s)
p=Path('kfield.py')
s=p.read_text().replace('exact low-rank update','regularised low-rank update').replace('the first load-bearing (weight 1)','the first weight-1').replace('before a load-bearing strut two cells ahead breaks','through a weight-1 break with midpoint beyond the specified distance')
s=s[:s.index('    d = 1e-6')] + '''    # Half the in-plane curl of the displacement on the appropriate crack face.
    om = -(kap + 1) * np.sin(np.arctan2(y, x)/2) / (4*mu*np.sqrt(2*np.pi*np.hypot(x, y)))
''' + s[s.index('    return np.stack([u, v, om]'):]
s=s.replace('            out.append((1.0 / s[e]', '''            if not np.isfinite(s[e]) or s[e] <= 0:
                raise RuntimeError("no tensile interior member")
            out.append((1.0 / s[e]''')
s=s.replace('seed=0):','seed=0, rim_width=1.01):').replace('E, nu, 1.01 * h','E, nu, rim_width * h')
s=s.replace('    first = int(np.argmax([heavy[x[1]] for x in r]))','''    first = next((i for i, (_, e, _) in enumerate(r) if heavy[e]), None)
    if first is None:
        raise RuntimeError("no heavy break within step limit")
    end = r[-1][1]
    mid = (P[M.a[end]] + P[M.b[end]])/2
    reached = bool(heavy[end] and mid[0] > reach)
    on_plane = bool(P[M.a[end], 1] * P[M.b[end], 1] < 0)''').replace('complete=len(r) < steps, nodes=len(P))','''complete=reached, nodes=len(P), before_heavy=first, end_on_plane=on_plane)''')
p.write_text(s)
p=Path('bloch.py')
s=p.read_text().replace('smallest uniaxial compressive strain giving a Bloch-periodic bifurcation','sampled static bifurcation strain, including the translation-free Gamma problem')
s=s.replace('        for i in range(nk + 1):','''        # At Gamma remove the two rigid translations without fixing rotations.
        gamma = sl.eigh(-s.assemble(kg)[2:, 2:], s.assemble(s.ke)[2:, 2:], eigvals_only=True)[-1]
        if gamma > 0:
            best = 1 / gamma
        for i in range(nk + 1):''')
s=s.replace('''                mu = sl.eigh(-s.assemble(kg, q), s.assemble(s.ke, q), eigvals_only=True,''','''                geom, elastic = s.assemble(kg, q), s.assemble(s.ke, q)
                if any(np.max(np.abs(M - M.conj().T)) > 1e-11 for M in (geom, elastic)):
                    raise RuntimeError("Bloch matrix is not Hermitian")
                mu = sl.eigh(-geom, elastic, eigvals_only=True,''')
p.write_text(s)
p=Path('run_all.py')
s=p.read_text().replace('Reproduces every number in FINDINGS.md','Runs the numerical experiments').replace('import time\n','')
s=s.replace('    t0 = time.time()\n','').replace('        t1 = time.time()\n','')
s=s.replace("'-march=native', '-ffast-math', '-fopenmp-simd', '-std=c++20', '-w'","'-ffp-contract=off', '-std=c++20', '-Wall', '-Wextra', '-Werror'")
s=s.replace("print(f'\\n   engine time {t1 - t0:.1f} s\\n\\n4. Independent verifier', flush=True)", "print('\\n4. Independent verifier', flush=True)").replace("    print(f'total time {time.time() - t0:.1f} s')\n","")
s=s.replace("if '--write' in sys.argv:", "if rc == 0 and '--write' in sys.argv:").replace('json.dump(data, f, indent=1, sort_keys=True)','json.dump(data, f, indent=1, sort_keys=True, allow_nan=False)')
s=s.replace('    F2 = bloch.Frame(P, A, St, 2)','''    F2 = bloch.Frame(P, A, St, 2)
    F3 = bloch.Frame(P, A, St, 3)''').replace('buckling=min(F2.buckling_strain(0), F2.buckling_strain(1)))','''buckling=min(F2.buckling_strain(0), F2.buckling_strain(1)),
                buckling_refined=min(F3.buckling_strain(0, 12), F3.buckling_strain(1, 12)))''')
s=s.replace("complete=all(x['complete'] for x in v),", """complete=all(x['complete'] for x in v), before_heavy=[x['before_heavy'] for x in v],
                end_on_plane=[x['end_on_plane'] for x in v],""")
s=s.replace("complete=k[1]['complete'], K_tips=", """complete=k[1]['complete'], before_heavy=k[1]['before_heavy'], end_on_plane=k[1]['end_on_plane'],
                              small_complete=k[0]['complete'], K_tips=""")
s=s.replace('two-cell advance not reached','break distance not reached').replace('each K is','each K is').replace('all crack tip positions in the period','sampled horizontal tip positions').replace('Pareto table','Periodic cells and crack patches').replace('K_t = same K_heavy in units sigma_f rho sqrt(T), T = thickest strut.', 'K_t uses physical thickness L*h*T, h = 1/3 for every third, 1 otherwise.').replace("c['T'] ** .5","(c['T'] / (3 if c['name'] == 'every third 0.1' else 1)) ** .5")
s=s.replace("f\"  energy {d['sea']", "f\"  unchecked {d['unchecked_stability']} energy {d['sea']")
p.write_text(s)
p=Path('independent_verifier.py')
s=p.read_text().replace('import json','''import os
from pathlib import Path
for var in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[var] = '1'
import json''').replace('density by exact scan-line','density by floating-point scan-line').replace('integrated exactly along','integrated piecewise along')
s=s.replace('main(sys.argv[1])',"""main(sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name("results.json"))""")
s=s.replace("        for c in data['cells']:\n            check_density", """        need(len(cells) == len(data['cells']) == 16, 'duplicate or missing cell')
        for c in data['cells']:
            need(c['complete'] and c['small_complete'], 'incomplete patch')
            need(c['K_heavy'] == min(t[0] for t in c['K_tips']) and
                 c['K_two'] == min(t[1] for t in c['K_tips']), 'wrong tip minimum')
            check_density""")
s=s.replace("            check_balance(c)","""            need(abs(m['nu'] - c['nu']) < 1e-8 and abs(m['E']*(3-2*c['rho'])/c['rho']-c['E_HS']) < 1e-8,
                 'Poisson ratio or bound ratio')
            check_balance(c)""")
s=s.replace("        check_matched(main)","""        for row in data['specimens']:
            need(not row['failed'] and row['max_residual'] <= 1.01e-8, 'unconverged specimen')
        check_matched(main)""")
s=s.replace('for a long crack','by two-point extrapolation').replace(', claim confirmed',', within comparison tolerance').replace(', stronger than the claimed position',', above minimum only')
p.write_text(s)
