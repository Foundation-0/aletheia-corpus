#!/usr/bin/env python3
"""Replay all zero-import Lean 4.37.1 modules and record axioms/error lines."""
import subprocess, pathlib, json, sys, time
root = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/repo_math')
lean = '[REDACTED_SECRET:unix_home_path]/.local/bin/lean'
files = sorted(root.glob('lean_bundle/**/*.lean'))
out = {'tool': lean, 'version': subprocess.check_output([lean, '--version'], text=True).strip(),
       'total': len(files), 'results': [], 'axiom_lines': {}, 'errors': []}
t0 = time.time()
for i, f in enumerate(files):
    rel = str(f.relative_to(root))
    p = subprocess.run([lean, str(f)], capture_output=True, text=True, timeout=300)
    ok = p.returncode == 0
    out['results'].append({'file': rel, 'rc': p.returncode, 'stdout_len': len(p.stdout), 'stderr_len': len(p.stderr)})
    if not ok:
        out['errors'].append({'file': rel, 'rc': p.returncode, 'stderr': p.stderr[:4000]})
    for line in p.stdout.splitlines():
        if 'axioms' in line:
            out['axiom_lines'][rel] = out['axiom_lines'].get(rel, []) + [line.strip()]
    if (i + 1) % 25 == 0:
        print(f'progress {i+1}/{len(files)} elapsed={time.time()-t0:.1f}s errors={len(out["errors"])}', flush=True)
out['elapsed_s'] = round(time.time() - t0, 2)
dest = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/lean_replay.json')
dest.write_text(json.dumps(out, indent=1))
print('DONE', out['total'], 'errors', len(out['errors']), 'elapsed', out['elapsed_s'], flush=True)
