"""Exact supplementary witnesses. Run from the scratch directory."""
from fractions import Fraction as Q
from pathlib import Path
import json

data = json.loads((Path(__file__).parent/'study'/'certificate.json').read_bytes())


def check(x, message):
    if not x:
        raise ValueError(message)


def native(sine):
    # Radius 60. Multiply by 900, then divide total by 45 and shift one place.
    result = []
    for g in range(6):
        base = 60**9
        scale = base*60**g
        def store(z):
            return Q((z*scale)//1,scale)
        prefix = Q(0)
        errors = []
        digits = []
        for j in range(10):
            square = store(prefix**2)
            cube = store(square*prefix)
            num = 900*store(sine)+cube
            target = 900*sine+prefix**3
            quot = store(num/45)
            pairs = [('square',square,prefix**2),('cube',cube,prefix**3),
                     ('A',900*store(sine),900*sine),('sum',num,target),
                     ('div45',quot,target/45),('shift',store(quot/60),target/2700)]
            for label,observed,ideal in pairs:
                delta = (observed*base)//1-(ideal*base)//1
                if delta:
                    errors.append([j+1,label,delta])
            prefix = Q(target*60**j//2700,60**j)
            digits.append(int(prefix*60**j)%60)
        result.append(errors)
    return digits,result


def tube():
    count = 0
    for j in range(-30,31):
        a = Q(j,60)
        c = 3*a-4*a**3
        for i in range(31-abs(j)):
            r = Q(i,60)
            delta = (1-4*a**2)*r-4*abs(a)*r**2-4*r**3/3
            def image(x):
                return (c+4*x**3)/3
            endpoint = min(image(a-r)-(a-r),(a+r)-image(a+r))
            check(endpoint == delta, 'radius')
            check(0 <= delta <= (1-abs(c))/3, 'range')
            check((delta == (1-abs(c))/3) == (i+abs(j)==30), 'sharp peak')
            count += 1
    return count


def capacity():
    count = 0
    for b in (2,3,5,7,10,60):
        for d in range(1,8):
            for k in range(2,151):
                h = 0
                while b**h < k:
                    h += 1
                f = d+h
                least = (b**d-1)*(b**f+k-1)
                most = (b**d-1)*k
                check(b**(d+f-1) <= least < b**(d+f), 'zero')
                check((most >= b**(d+h-1)) == (k*(1-Q(1,b**d)) >= b**(h-1)), 'upper')
                check(most < b**(d+h), 'cap')
                count += 1
    return count


lo, hi = [Q(x)*60 for x in data['inputs']['1']]
corrected = native(lo)
check(corrected == native(hi), 'native endpoint')
check(corrected[0] == data['corrected'][:10], 'native corrected')
historical = native(Q(data['transmission']['sine3']))
check(historical[0] == [r[0] for r in data['transmission']['table2']], 'native transmitted')
print(json.dumps(dict(native_corrected=corrected,native_historical=historical,
                      radius_cases=tube(),width_cases=capacity()),sort_keys=True))
