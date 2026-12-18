"""Exact neighbouring shells and the elementary incidence bounds."""
from collections import Counter
from itertools import product
import json
from math import isqrt

def representations(m):
    B = isqrt(2*m)
    return sum(x*x+x*y+y*y == m for x,y in product(range(-B,B+1), repeat=2))

def main():
    base = [1,3,4,7,13,19,21,49,63,91]
    shells = {}
    for m in base:
        counts = [representations(m*3**i) for i in range(4)]
        if len(set(counts)) != 1:
            raise AssertionError((m, counts))
        shells[m] = counts
    cherry = {}
    for n in (8,9,10,11,12,13,14,16,32,64,128):
        lower = sum(max(0, 2*i-n) for i in range(1,n))
        if lower != (n-1)**2 // 4 or lower >= n*(n-1):
            raise AssertionError(n)
        cherry[n]=[lower,n*(n-1)]
    modes = {}
    for key,(x,y,z) in enumerate([(126,-56,126),(160,-64,176)],8):
        modes[key]={'trace':x+z,'det':x*z-y*y}
        if x<=0 or modes[key]['det']<=0:
            raise AssertionError(key)
    print(json.dumps({'norms_times_3_to_k_0_to_3':shells,
                      'cherry_bounds':cherry, 'centred_signless_forms':modes},indent=2))
if __name__ == '__main__':
    main()
