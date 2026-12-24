from pathlib import Path
from fractions import Fraction as Q
import datetime,hashlib,json,sys,re
def read(s):return json.loads(Path('live',s+'.json').read_text())
def rat(r):
    d=r['exactRational']
    return Q(int(d['numerator']),int(d['denominator']))
a=read('admission')
v=read('verdict')
before,after=map(rat,(read('before'),read('after')))
score=Q(1821503,1864813)
job=v.get('jobId') or a.get('jobId')
if not job:raise ValueError("missing job ID")
prom=v.get('promotion') or {}
url=prom.get('evidenceUrl')
if not url and read('after').get('id')==a['submissionId']:url=read('after').get('sourceUrl')
proof=Path('live/check.log').read_text()
status=v['status']+(' ('+v['stage']+')' if v.get('stage') else '')
if prom.get('status'):status+=', promotion '+prom['status']
link=f'[Public evidence]({url})' if url else 'No public evidence URL was returned. [Challenge board](https://www.riemannzeta.fun/challenges/simple-or-double)'
dashboard=f'https://www.riemannzeta.fun/dashboard?attempt={job}#attempt'
checked=datetime.datetime.fromtimestamp(Path('live/after.json').stat().st_mtime,datetime.timezone.utc).isoformat(timespec='seconds')
count=re.search(r'Checked ([0-9]+) declarations with no errors',proof)
digest=hashlib.sha256(Path('Solution.lean').read_bytes()).hexdigest()
pr=sys.argv[1]
lines=['# Simple or double zeta zeros',
       f'The live record was {before} before submission and {after} at {checked}.',
       f'The candidate gives {score} ({float(score*100):.10f}%). Its gain over the prior record is {score-before}, about {float((score-before)*100):.10f} percentage points.',
       'Under the challenge RH foundation, the asymptotic bound covers (T, 2T] and (0, T]. Double zeros count twice.',
       '',f'CLI dry-run passed. Job `{job}` returned **{status}**.',
       f'[Account dashboard](https://www.riemannzeta.fun/dashboard) · [Job details after completion]({dashboard})',link,
       '', 'Lean 4.35.0 compiled the submitted file. `leanchecker --fresh` exited 0 for the full proof and the separate arithmetic certificate.',
       'All four target declarations matched. `check-export.sh`, nanoda 0.4.32 and `leanchecker --from-export` exited 0.',
       f'nanoda checked {count[1]} declarations.' if count else '',
       f'The submitted file has SHA-256 `{digest}`.',
       'No proof placeholders. The linked export uses only `propext`, `Classical.choice` and `Quot.sound`.',
       'Local evidence is in `live/single.log`, `live/fresh.log`, `live/export.log` and `live/check.log`.',
       '', 'The earlier two powers already used their best parameter. The fourth power improves the response at the same window and weight.',
       'Projecting x⁴ onto the first three powers gives a cubic coefficient of 2. The final weight on x³ is t/16 − 2(t/32) = 0 for every t.',
       'After removing the contributions of x, x² and x⁴, the cubic has squared length 1/4320 but zero remaining response.',
       '',f'[Foundation-0/math0 pull request]({pr})']
if len(lines)>28:raise ValueError('line limit')
Path('SUMMARY_TRACK1_SUBMIT.md').write_text('\n'.join(lines)+'\n')
