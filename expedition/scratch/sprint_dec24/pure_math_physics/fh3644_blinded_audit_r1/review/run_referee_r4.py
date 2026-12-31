"""Three-mode parity runner for referee_recheck.py (stdlib only).

Usage: python3 -I -B run_referee_r4.py <submission_dir> <out_json> [extra verifier args...]
Runs the verifier under -I -B, -I -O -B and -I -B -W error (in parallel), records exit code,
stdout SHA-256, stderr size and wall time, and requires: exit 0, empty stderr, byte-identical
stdout across the three modes, and a final 'REFEREE PASS' line.
"""
import hashlib
import json
import platform
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERIFIER = HERE / 'referee_recheck.py'
MODES = [('isolated', ['-I', '-B']), ('optimized', ['-I', '-O', '-B']), ('warnings_as_errors', ['-I', '-B', '-W', 'error'])]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def main(argv):
    if len(argv) < 2:
        print(__doc__)
        return 2
    sub, out = Path(argv[0]).resolve(), Path(argv[1])
    extra = argv[2:]
    procs = []
    for name, flags in MODES:
        cmd = [sys.executable] + flags + [str(VERIFIER), str(sub)] + extra
        procs.append((name, flags, cmd, time.time(), subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=str(HERE))))
    runs = []
    outs = []
    for name, flags, cmd, t0, p in procs:
        so, se = p.communicate()
        dt = time.time() - t0
        outs.append(so)
        runs.append({'mode': name, 'argv': flags + ['referee_recheck.py', '<submission_dir>'] + extra, 'exit': p.returncode,
                     'stdout_bytes': len(so), 'stdout_sha256': sha(so), 'stderr_bytes': len(se),
                     'stderr_text': se.decode('utf-8', 'replace')[-2000:], 'wall_seconds': round(dt, 1)})
    identical = all(o == outs[0] for o in outs)
    text = outs[0].decode('utf-8', 'replace')
    lines = text.rstrip('\n').split('\n')
    passed = identical and all(r['exit'] == 0 and r['stderr_bytes'] == 0 for r in runs) and lines[-1].startswith('REFEREE PASS')
    for r in runs:
        r['pass'] = r['exit'] == 0 and r['stderr_bytes'] == 0 and identical
    receipt = {
        'verifier': 'referee_recheck.py',
        'verifier_sha256': sha(VERIFIER.read_bytes()),
        'runner_sha256': sha(Path(__file__).resolve().read_bytes()),
        'python': platform.python_version(),
        'extra_args': extra,
        'input_sha256': {f: sha((sub / f).read_bytes()) for f in ('survey.json', 'witnesses.json')},
        'runs': runs,
        'stdout_identical_across_modes': identical,
        'overall_pass': passed,
        'passed_modes': sum(r['pass'] for r in runs),
        'stdout_sha256': sha(outs[0]),
        'stdout': lines,
    }
    out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print('parity: %d/3 modes pass, identical=%s, overall=%s' % (receipt['passed_modes'], identical, passed))
    return 0 if passed else 1


if __name__ == '__main__':
    raise SystemExit(main(sys.argv[1:]))
