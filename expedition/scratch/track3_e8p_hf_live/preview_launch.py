"""Preview the corrected Wave-4 launch without allocating hardware."""
import json
import shlex
import subprocess
from pathlib import Path


here = Path(__file__).resolve().parent
job = json.loads((here / 'hf_job_inspect.json').read_text())[0]
cmd = ['hf', 'jobs', 'run', '--dry-run', '--name', 'e8p-wave4-continuous-qat',
       '--flavor', 'l4x1', '--timeout', '15m', '--attempts', '1', '--detach']
for k, v in sorted(job['environment'].items()):
    cmd.extend(['--env', f'{k}={v}'])
cmd.extend(['--', job['docker_image'], 'bash', '-ec', job['command'][1]])
p = subprocess.run(cmd, capture_output=True, text=True, check=True)
preview = p.stderr + p.stdout
expected = shlex.join(cmd[-3:])
if expected not in preview or '(dry run) Job not submitted.' not in preview:
    raise SystemExit('CLI preview did not confirm exact container argv')
(here / 'corrected_dry_run.txt').write_text(preview)
print('Exact container argv verified; dry run only.')
