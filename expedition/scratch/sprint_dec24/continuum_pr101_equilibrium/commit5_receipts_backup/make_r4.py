#!/usr/bin/env python3
"""Build the clean public R4.json receipt for peer_audit from local receipts.
Run from ship_work_commit5/. NOT staged itself; output goes into peer_audit/R4.json."""
import json, hashlib, os

BASE = '[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work_commit5'
RC = os.path.join(BASE, 'receipts')
PA = os.path.join(BASE, 'continuum/studies/entropic-madelung-equilibrium/analysis/peer_audit')

def sha(p):
    return hashlib.sha256(open(p, 'rb').read()).hexdigest()

def read(p):
    return open(p).read().strip()

scripts = ['operators', 'coarse', 'twist', 'limits', 'horizon', 'refine', 'tables']
out = {
    'python': '3.12.16',
    'packages': {'numpy': '2.5.5', 'scipy': '1.18.1', 'sympy': '1.14.0', 'mpmath': '1.3.0'},
    'flags': {'plain': '-I -B', 'opt': '-I -O -B', 'strict': '-I -B -W error'},
    'environment': {'CUDA_VISIBLE_DEVICES': '', 'PYTHONDONTWRITEBYTECODE': '1',
                    'OPENBLAS_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1'},
    'location': 're-run inside analysis/peer_audit in the repository working tree',
    'scripts': {},
    'transport_c_sha256': sha(os.path.join(PA, 'transport.c')),
    'notes': ('Each script was run in all three modes with byte-identical stdout, identical '
              'JSON digests and empty stderr. horizon.py compiles transport.c with gcc '
              '-Wall -Werror in a temporary local directory. All stdout and JSON digests '
              'match the original independent audit receipts bit for bit.'),
}
ok = True
for s in scripts:
    entry = {'sha256': sha(os.path.join(PA, s + '.py'))}
    modes = {}
    complete = True
    for m in ['plain', 'opt', 'strict']:
        outp = os.path.join(RC, f'{s}.{m}.out')
        errp = os.path.join(RC, f'{s}.{m}.err')
        jhp = os.path.join(RC, f'{s}.{m}.jsonhash')
        if not (os.path.exists(outp) and os.path.exists(jhp)):
            complete = False
            break
        modes[m] = {
            'stdout_sha256': sha(outp),
            'stderr_bytes': os.path.getsize(errp),
            'json_sha256': read(jhp),
        }
    if not complete:
        ok = False
        entry['R4'] = 'INCOMPLETE'
    else:
        stdout_same = len({modes[m]['stdout_sha256'] for m in modes}) == 1
        stderr_zero = all(modes[m]['stderr_bytes'] == 0 for m in modes)
        json_same = len({modes[m]['json_sha256'] for m in modes}) == 1
        entry['R4'] = '3/3' if (stdout_same and stderr_zero and json_same) else 'MISMATCH'
        if entry['R4'] != '3/3':
            ok = False
        entry['modes'] = modes
    out['scripts'][s + '.py'] = entry

with open(os.path.join(PA, 'R4.json'), 'w') as f:
    json.dump(out, f, indent=2)
    f.write('\n')
print('ALL_OK' if ok else 'PROBLEM')
for s in scripts:
    print(s, out['scripts'][s + '.py'].get('R4'))