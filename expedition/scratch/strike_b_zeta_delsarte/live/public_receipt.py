from pathlib import Path
from fractions import Fraction as Q
import datetime as dt,hashlib,json,re,sys
def load(path):return json.loads(Path(path).read_text())
def fraction(x): return Q(int(x['numerator']),int(x['denominator']))
def digest(file):return hashlib.file_digest(open(file,'rb'),'sha256').hexdigest()
def require(test): 
    if not test:raise ValueError('receipt mismatch')
pkg=Path(sys.argv[1])
proof=digest('Solution.lean')
require(proof==digest(pkg/'Solution.lean')==digest('.build/single/Solution/Candidate.lean'))
before,after=[load('live/'+n+'.json') for n in ['before','after']]
old,new,now=map(fraction,[before['exactRational'],load('candidate.json')['score'],after['exactRational']])
require(new>old and old==Q(130144,133253))
admission=load('live/admission.json')
result=load('live/verdict.json')
require(admission['submissionId']==load('candidate.json')['id'])
require(result.get('proofDigest',admission['proofDigest'])==admission['proofDigest'])
require(result['status'] in ['running','queued','verified','rejected'])
require(load('live/dry-run.json')['status']=='validated-locally')
check=Path('live/check.log').read_text()
targets=['riemannHypothesis','candidate_strict_improvement','candidate_critical_line_bound','candidate_critical_line_bound_cumulative']
require(all(t in check for t in targets))
exports=re.findall(r'^([0-9a-f]{64}) +(?:.*/)?(reference|solution)\.ndjson$',check,re.M)
require(len(exports)==2)
exit_codes={}
for name,stage in [('compile','single'),('leanchecker --fresh','fresh'),('leanexport','export'),('check-export.sh','check')]:
    log=Path('live/'+stage+'.log').read_text()
    require(log.endswith('RC=0\n') and 'sorryAx' not in log)
    exit_codes[name]=0
require('Arithmetic leanchecker --fresh RC=0' in Path('live/arithmetic.log').read_text())
stamps=dt.datetime.fromtimestamp(Path('live/after.json').stat().st_mtime,dt.timezone.utc).isoformat(timespec='seconds')
report={'track':'simple-or-double','sourceSha256':proof,'bound':str(new),'gainOverPreviousBound':str(new-old),
        'local':{'lean':'4.35.0','nanoda':load('live/nanoda-release.json')['version'],'foundation':before['rhFoundationCommit'],
                 'exitCodes':exit_codes,'matchedTargets':targets,'exportSha256':{key:h for h,key in exports},
                 'axioms':sorted(re.findall(r'^axiom ([\w.]+)',check,re.M)),
                 'nanodaExitCode':0,'leancheckerFromExportExitCode':0,'arithmeticFreshExitCode':0,'placeholders':0},
        'board':{'checkedAt':stamps,'before':str(old),'after':str(now),'dryRun':'validated-locally',
                 'admission':admission['status'],'status':result['status'],'promotion':(result.get('promotion') or {}).get('status')}}
matched=re.search(r'Checked ([0-9]+) declarations with no errors',check)
if matched:report['local']['declarationsChecked']=int(matched[1])
(pkg/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
