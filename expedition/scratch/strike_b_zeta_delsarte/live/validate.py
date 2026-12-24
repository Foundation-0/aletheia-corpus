from fractions import Fraction
from pathlib import Path
import re, json, hashlib
def need(ok, msg):
    if not ok:
        raise SystemExit(msg)
def score(obj):
    return Fraction(int(obj['numerator']),int(obj['denominator']))
m=json.loads(Path("candidate.json").read_text())
old=json.loads(Path("live/record.log").read_text())
ref=Path("live/Low.lean").read_text()
solution=Path("Solution.lean").read_text()
spec=Path(".build/spec/ChallengeDeps/CandidateSpec.lean").read_text()
for field,expected in [('currentRecordKappa',score(old['exactRational'])),('candidateKappa',score(m['score']))]:
    need(f'def {field} : ℝ := ({expected.numerator} : ℝ) / {expected.denominator}' in spec,field)
def types(text):
    return [' '.join(s.split()) for s in re.findall(r'theorem candidate_.*?(?=:= by)',text,re.S)]
need(len(types(ref))==3 and types(ref)==types(solution),'signatures')
need(Path(".build/ref/Reference.lean").read_text()==ref,'reference')
need(Path(".build/single/Solution/Candidate.lean").read_text()==solution,'compiler input')
need(Path('live/single.log').read_text().startswith(hashlib.sha256(solution.encode()).hexdigest()),'build hash')
for text in [solution]+[p.read_text() for p in Path('live/decoded').glob('chunk*.txt')]:
    need(not re.search(r'\b(sorry|admit|native_decide|axiom)\b|/home/|/Users/|EXP-Q|LPI-|SOP-|AUDIT-|Track S\d|ghp_\w{30}|github_pat_|jobToken|session.json',text),'forbidden term')
need(len(list(Path('live/decoded').glob('chunk*.txt')))==11,'chunks')
print('All three signatures match, 11 decoded sections, no placeholders or private paths. Source matches build input.')
for stage in ['single','fresh','export','check']:
    need(Path(f'live/{stage}.log').read_text().endswith('RC=0\n'),stage)
check=Path("live/check.log").read_text()
for key in ['Matched target declarations', 'candidate_strict_improvement','candidate_critical_line_bound','riemannHypothesis','candidate_critical_line_bound_cumulative','Checked ', 'declarations with no errors']:
    need(key in check,key)
need(sorted(re.findall(r'^axiom ([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)',check,re.M))==['Classical.choice','Quot.sound','propext'],'axioms')
print('Kernel and target receipts passed.')
