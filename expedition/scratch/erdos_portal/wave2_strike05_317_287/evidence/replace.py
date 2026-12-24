from pathlib import Path
code=Path('fill.py').read_text()
code=code[:code.index('    x=10**30')] + '''
    a=116946569
    misses={int(s.split()[0]) for s in open("newer") if "FAIL" in s}
    for i in range(1,181):
        a=a*10072//10000
        if i in misses:jobs.append((i,2*a**127))
    with ProcessPoolExecutor(3,mp_context=multiprocessing.get_context("fork")) as pool:
        list(pool.map(get,jobs))
'''
exec(code)
