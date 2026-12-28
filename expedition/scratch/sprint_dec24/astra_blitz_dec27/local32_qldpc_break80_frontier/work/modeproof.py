from pathlib import Path
import hashlib
import runpy
import sys
import subprocess
sys.argv = ['reconcile','all']
merge = runpy.run_path('work/reconcile.py')['merge']
def digest(s):return hashlib.sha256(s).hexdigest()
lines=['mode,records,transcript_sha256,corruptions,rejections_sha256']
for mode in ('','-O','-W error'):
 good=merge(mode).encode()
 negative=Path('work/neg'+mode+'.csv').read_bytes()
 if good!=Path('deliverable/results/python.csv').read_bytes() or negative!=Path('deliverable/results/negative.csv').read_bytes():raise ValueError('parity')
 opts='-I -B'+(' '+mode if mode else '')
 lines.append(','.join([opts,str(len(good.splitlines())-1),digest(good),str(len(negative.splitlines())-1),digest(negative)]))
Path('deliverable/results/modes.csv').write_text('\n'.join(lines)+'\n')
