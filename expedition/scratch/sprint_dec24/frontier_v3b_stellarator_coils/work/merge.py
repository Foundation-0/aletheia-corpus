import re
a=open('ss.py').read(); b=open('opt.py').read()
a=a.replace('import numpy as np, time\n','import json, os, sys, time, warnings\nimport numpy as np\nimport scipy.linalg as sla\n')
i=a.index('class Mono:'); j=a.index('def group('); a=a[:i]+a[j:]
b=b.replace("import numpy as np, time, sys, json\nfrom numpy import pi, cos, sin\nfrom ss import *\nimport scipy.linalg as sla, warnings\n",""); b=b.rstrip()+'''


def problem(st):
    mk = {'mod': Fourier, 'planar': Planar}; return Problem(st['nfp'], [mk[k](M, 64) for k, M in st['shapes']], [Surf(st['nfp'], *s) for s in st['surfaces']], st['options']), np.array(st['x'])

def states(): return json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'coils', 'solver_states.json')))

def selfcheck():
    "shipped optimum: Jacobian against central differences, and distance from stationarity"
    ok = True
    for n, st in states().items():
        p, x = problem(st); r, J = p.residual(x); f = p.fmt(p.info); v = np.random.default_rng(1).normal(size=p.n); q = Problem(p.nfp, p.coils, p.surfs, dict(p.o, kmax=99., dcc=0., dcs=0., Lmax=99., well=None, wpl=0.)); _, Jq = q.residual(x)
        fd = (q.residual(x+1e-6*v, False)-q.residual(x-1e-6*v, False))/2e-6; e = abs(fd-Jq@v).max()/abs(Jq@v).max(); g = np.linalg.norm(J.T@r)/np.linalg.norm(r)/np.linalg.norm(J); ok &= e < 1e-6
        print('  %-24s objective %.3e  Jacobian error %.0e  |J^T r|/(|J||r|) %.0e  %s' % (n, r@r, e, g, f))
    return ok

def rerun(name, sec=60.):
    p, x = problem(states()[name]); x, f = p.lm(x, 4000, verbose=5, tmax=sec, tol=1e-6); print('final objective %.4e  ' % f+p.fmt(p.info)); return 0


if __name__ == '__main__': sys.exit(0 if selfcheck() else 1)
'''
b=b.replace("tf","tf")
s=a.rstrip()+'\n\n'+b
s=s.replace('"""Single-stage vacuum QA solver:','"""Single-stage vacuum quasi-axisymmetry solver (the program that produced the coil sets):')
open('../deliverable/single_stage_solver.py','w').write(s)
