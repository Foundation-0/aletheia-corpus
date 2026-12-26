"""Fixed-look statistics. No GPU dependencies."""
from fractions import Fraction
import json
import math
from pathlib import Path
from statistics import fmean
from partition_and_nulls import binom_upper_tail_exact, holm_adjust_exact, require

A = Path('../schurdiff_stage1')
ARMS = ('B', 'null_memoryless', 'null_swapped_fit')
ALL = ('full', *ARMS)


def prior():
    for path in (A/'telemetry.json', A/'repair/telemetry.json'):
        t = json.loads(path.read_bytes())
        require(t['rc']==0 and t['post_mib']<50 and t['faults']==[], 'Track A exit')
    scores = json.loads((A/'replay_schurdiff_s1.json').read_bytes())['scores']
    return [counts(scores['schur'], scores[k], False) for k in ('pact','shuffle')]


def counts(a,b,lower=True):
    require(len(a)==len(b), 'unpaired')
    win = sum(x<y if lower else x>y for x,y in zip(a,b))
    tie = sum(x==y for x,y in zip(a,b))
    return [win,len(a)-win-tie,tie]


def quality(rows,track_a):
    ppl = {}
    for k in ALL:
        require(len(rows[k])==604 and all(0<v<100 and math.isfinite(v) for v in rows[k]),'NLL')
        ppl[k] = [math.exp(fmean(rows[k][:600])),math.exp(fmean(rows[k][600:]))]
    pairs = [counts(rows['B'][:600],rows[k][:600]) for k in ARMS[1:]]
    raw = [binom_upper_tail_exact(w,w+l) for w,l,_ in track_a+pairs]+[Fraction(1)]*2
    adj = holm_adjust_exact(raw)
    gains = [1-ppl['B'][0]/ppl[k][0] for k in ARMS[1:]]
    ratio = ppl['B'][0]/ppl['full'][0]
    checks = dict(holm_memoryless=adj[2]<Fraction(1,100),holm_swapped=adj[3]<Fraction(1,100),
                  gain_memoryless=gains[0]>=.01,gain_swapped=gains[1]>=.01,
                  full=ratio<=1.12,wt2=ppl['B'][1]<=20.1)
    return dict(ppl=ppl,counts=pairs,gains=gains,ratio=ratio,raw=list(map(str,raw)),
                adjusted=list(map(str,adj)),checks=checks,passed=all(checks.values()))
