from hashlib import sha256
from pathlib import Path
from collections import Counter
import os,subprocess,json,re
P,S,D,A=(Path(os.environ[x]) for x in ['P','S','D','A'])
def expect(b,txt):
    if not b: raise RuntimeError(txt)
def git(*a): return subprocess.check_output(['git','-C',P,*a], text=True).strip()
def digest(f): return sha256(f.read_bytes()).hexdigest()
head=git('rev-parse','HEAD')
branch=git('branch','--show-current')
expect(not git('status','--porcelain'),'dirty')
expect(not git('diff','--check','HEAD^','HEAD'),'whitespace')
summary=(D/'SUMMARY.md').read_text()
report=(D/'ROUND4_B.md').read_text()
score=json.loads((D/'COMBO_SCORECARD.json').read_text())
h=json.loads((D/'HEADLINER_ENTRY.json').read_text())
m=json.loads((S/'manifest.json').read_text())
expect(set(score)==set('combo problem status rounds_completed branch commit_sha lean_theorems axioms_clean python_r4_clean key_pingpong_unlocks'.split()),'keys')
expect(score['combo']==json.loads((D/'PINGPONG_STATUS.json').read_text())['combo'],'combo')
expect(score['status']=='PASS' and score['rounds_completed']==4 and len(score['key_pingpong_unlocks'])>=4,'status')
expect(score['axioms_clean'] is True and score['python_r4_clean'] is True,'tests')
expect(len(summary.splitlines())<=25,'summary length')
expect(score['commit_sha']==head==h['staged_commit'] and head in report and head in summary,'commit SHA')
expect(score['branch']==branch==h['branch'] and branch in report and branch in summary,'branch')
expect(score['lean_theorems']==m['theorem_count']==h['lean']['public_theorems']==68,'theorems')
expect(h['lean']['headline_theorems']==m['headline_theorems'],'headline selection')
for f in [*S.iterdir(),D/'PR_BODY.md',A/'final/verify-0.stdout']:
    sh=digest(f)
    expect(sh in summary and sh in report, (f,sh))
    if f.parent==S:
        expect(f.read_bytes()==subprocess.check_output(['git','-C',P,'show','HEAD:'+str(f.relative_to(P))]),f)
expect(digest(A/'final/axioms.log') in report,'axiom hash')
expect(h['python']['stdout_sha256']==m['python_verification']['stdout_sha256']==digest(A/'final/verify-0.stdout'),'stdout hash')
expect(all(v in (A/'final/receipt').read_text() for v in ('build rc=0 66s','fresh rc=0 117s','replay rc=0 65s')),'receipt')
expect(len(list(P.rglob('*.olean*')))==0,'olean artifacts')
for i in ['Audit.lean','EvenRowBipartiteRamsey.lean','EvenRowBipartiteRamsey.olean']:
    expect(digest(A/'final'/i)==digest(next((A/'reproduction').glob('*/'+i))), 'reproduction '+i)
print('PASS. Committed bytes, hashes, axiom audit, four-round reports and scorecard agree.')
print('Summary lines',len(summary.splitlines()),'commit',head,'branch',branch)
