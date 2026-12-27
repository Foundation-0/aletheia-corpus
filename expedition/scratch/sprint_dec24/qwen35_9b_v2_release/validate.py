from pathlib import Path
import sys,ast
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from exp2 import analyze
import scipy.stats as ss
from protocol import grade, repeated
def validate():
    for p in HERE.glob('*.py'):
        check(not any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(p.read_text()))),p.name)
    check(sha('qwen35_spheremap.py')==sha(DEST/'qwen35_spheremap.py'),'runtime copy')
    result=analyze(read('down_scores.json'))
    check(result==read('exp2_qwen35_cliff_predictor.json'),'statistics replay')
    for t,tests in result['tests'].items():
        for x,d in tests.items():
            rows=result['rows']
            r=ss.spearmanr([v[x] for v in rows],[v[t] for v in rows]).statistic
            check(abs(r-d['rho'])<1e-14,'rank crosscheck')
    check(grade(2,'for i in range(p*p, n+1, p):\n    sieve[i] = False'),'sieve')
    check(not grade(2,'for i in range(p*p, n, p):\n    sieve[i] = False'),'bad sieve')
    check(repeated([3,4,3,4,3,4]) and not repeated([3,4,3,4]),'repeat')
    print(sha('exp2_qwen35_cliff_predictor.json'),sha('qwen35_spheremap.py'))
if __name__=='__main__': validate()
