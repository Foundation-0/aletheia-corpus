"""Generate verify/claims_1210.txt and verify/claims_neg.txt from verifier A's exact data."""
import sys
sys.path.insert(0, '../verify')
import verifier_a as V
from fractions import Fraction
pos, neg = [], []
dmax = '79238096535390154478342194618765038722392907207825438 81727606403062853596766096017766921944452742445065375'
ns = list(range(2, 41)) + [100, 200, 204, 500, 1000, 1322, 1460, 1500]
for n in ns:
    m = V.exact_M(n)[0]
    pos.append('EXACT %d %d %d' % (n, m.numerator, m.denominator))
w204 = V.exact_M(204)[1]; w1322 = V.exact_M(1322)[1]; w1500 = V.exact_M(1500)[1]
for n, w in ((204, w204), (1322, w1322), (1500, w1500)):
    pos.append('WITNESS %d %s' % (n, ','.join(map(str, w))))
pos += ['SANDWICH 1500', 'DEFECT_MAX 16 1500 204 ' + dmax, 'EQSET 1500 1 1 2,3,4,6',
        'DEFECT_LE 1500 1 1', 'UBOUND 1501 100000 991 1000']
m204 = V.exact_M(204)[0]; m6 = V.exact_M(6)[0]; m1000 = V.exact_M(1000)[0]; m1322 = V.exact_M(1322)[0]; m1499 = V.exact_M(1499)[0]
bad = list(w204); bad[bad.index(202)] = 200
neg += ['EXACT 204 %d %d' % (m204.numerator + 1, m204.denominator),
        'EXACT 204 %d %d' % (m204.numerator, m204.denominator + 1),
        'EXACT 2 2 1',
        'EXACT 6 %d %d' % ((m6 - Fraction(1, 10**6)).numerator, (m6 - Fraction(1, 10**6)).denominator),
        'EXACT 1000 %d %d' % ((m1000 + Fraction(1, 10**30)).numerator, (m1000 + Fraction(1, 10**30)).denominator),
        'EXACT 1322 %d %d' % ((m1322 - Fraction(1, 1321)).numerator, (m1322 - Fraction(1, 1321)).denominator),
        'EXACT 1500 %d %d' % (m1499.numerator, m1499.denominator),
        'EXACT 0 1 1',
        'EXACT 204 12x 7',
        'WITNESS 204 ' + ','.join(map(str, sorted(bad))),
        'WITNESS 204 ' + ','.join(map(str, sorted(list(w204) + [2]))),
        'WITNESS 204 ' + ','.join(map(str, sorted(list(w204) + [204]))),
        'WITNESS 204 ' + ','.join(map(str, list(w204) + [w204[-1]])),
        'WITNESS 204 ' + ','.join(map(str, list(w204)[:-1])),
        'WITNESS 30 1',
        'WITNESS 1322 ' + ','.join(map(str, list(w1322)[1:])),
        'DEFECT_MAX 16 1500 203 ' + dmax,
        'DEFECT_MAX 16 1500 204 79238096535390154478342194618765038722392907207825439 81727606403062853596766096017766921944452742445065375',
        'DEFECT_MAX 1500 16 204 ' + dmax,
        'EQSET 1500 1 1 2,3,4',
        'EQSET 1500 1 1 2,3,4,6,8',
        'DEFECT_LE 1500 99 100',
        'DEFECT_LE 1500 0 1',
        'UBOUND 1001 1500 1 1',
        'UBOUND 1501 100000 98 100',
        'UBOUND 2 1000 1 1',
        'UBOUND 50001 100000 92 100',
        'UBOUND 1501 100000 991 0',
        'UBOUND 1501 100000 -1 1',
        'FROBNICATE 204 1 1']
open('../verify/claims_1210.txt', 'w').write('# Erdos #1210 positive claims (all must PASS)\n' + '\n'.join(pos) + '\n')
open('../verify/claims_neg.txt', 'w').write('# Erdos #1210 negative controls (all must FAIL)\n' + '\n'.join(neg) + '\n')
print(len(pos), 'positive;', len(neg), 'negative')
