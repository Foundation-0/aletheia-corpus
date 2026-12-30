"""Optional cap-extension trials, CPU only. No writes to existing arrays."""
from search_design import replay, json, HERE, np
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from math import isqrt
def trial(settings):
    z = replay(23,**settings)
    ns = [sum(v*v for v in row) for row in z]
    p,q = 0,1
    for i,x in enumerate(z):
        for j in range(i):
            dot = sum(u*v for u,v in zip(x,z[j]))
            if dot>0 and dot*dot*q>p*ns[i]*ns[j]:
                p,q = dot*dot,ns[i]*ns[j]
    print(len(z),isqrt(p*10**40//q), settings['omit'],settings['ratio'],settings['initial'],settings['end'],flush=True)
    if F(p,q)<F('0.090909090909')**2:
        return z,settings
def main():
    params = json.loads((HERE/'seeds.json').read_text())['23-99']
    opts=[]
    for initial,ratio in [('0.266','0.133'),('0.277','0.137'),('0.278','0.141'),('0.26','0.135')]:
        for end in ['0.16','0.22','0.12']:
            for omit in [[13,63],[13,14],[63,14],[13],[]]:
                opts.append(dict(params,initial=initial,ratio=ratio,end=end,omit=omit,gap='9.3e-14',iterations=4700))
    with ProcessPoolExecutor(max_workers=3) as pool:
        for i,item in enumerate(pool.map(trial, opts)):
            if item:
                (HERE/f'extended-{i}.json').write_text(json.dumps(item))
if __name__=='__main__':
    main()
