from pathlib import Path
import sys,ast
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from predictor import analyze
import scipy.stats as ss
from protocol import grade, repeated
def validate():
    for p in HERE.glob('*.py'):
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_text()))),p.name)
    check(sha('gemma4_spheremap.py')==sha(DEST/'gemma4_spheremap.py'),'runtime copy')
    result=analyze(read('down_scores.json'))
    original=read(DEST/'cliff_predictor_receipt.json')
    # Float64 Gram eigensolvers vary at the numerical noise floor. Retain
    # both errors. Require exact equality of the complete statistical replay.
    replay=result['invariance'].pop('max_rel_diff')
    first=original['invariance'].pop('max_rel_diff')
    print('spectral relative errors',first,replay)
    check(0<=max(first,replay)<1e-8,'orthogonality')
    check(result==original,'statistics replay')
    for t,tests in result['tests'].items():
        for x,d in tests.items():
            rows=result['rows']
            r=ss.spearmanr([v[x] for v in rows],[v[t] for v in rows]).statistic
            check(abs(r-d['rho'])<1e-14,'rank crosscheck')
    check(grade(2,'for i in range(p*p, n+1, p):\n    sieve[i] = False'),'sieve')
    check(not grade(2,'for i in range(p*p, n, p):\n    sieve[i] = False'),'bad sieve')
    check(repeated([3,4,3,4,3,4]) and not repeated([3,4,3,4]),'repeat')
    print(sha(DEST/'cliff_predictor_receipt.json'),sha('gemma4_spheremap.py'))
    return replay
if __name__=='__main__': validate()
