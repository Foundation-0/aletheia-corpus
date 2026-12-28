import sys
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
import report as a
from summary_intro import intro,pilot,depth_note
bad=[k for k,v in a.summary.items() if not v['telemetry']['stage']['valid']]
for k,v in a.summary.items():
    print(k,v['telemetry']['gaps_over_limit'])
    if k!='reference':
        if not v['telemetry']['deployment']['valid'] or not (v['telemetry']['warmup'] or {'valid':True})['valid']: raise ValueError(k)
    if any(t<0 or t+gap/1000>1 for t,gap in v['telemetry']['gaps_over_limit']): raise ValueError('gap')
a.telegram=f"All 356 timed deployment windows and 27 timed warmups passed. Each of the {len(bad)} whole-stage traces had one gap above 50 ms in the first second, outside the paired intervals. Whole-stage energy therefore fails the sampling check. All original samples are retained."
if 'receipt' in sys.argv: a.receipt()
else: (a.d/'RESULTS.md').write_text(a.results(intro,pilot,depth_note,a.telegram))
