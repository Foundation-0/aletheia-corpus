p='deliverable/battery_cert_engine.py'; s=open(p).read()
def r(a,b,c=1):
    global s
    if s.count(a)!=c: raise SystemExit("count %d: %s"%(s.count(a),a[:60]))
    s=s.replace(a,b)
r('hmin=Q(1, 256), fine=()):','hmin=Q(1, 256), fine=(), resume=None):')
r('    fine lists (start, end, h) windows in which steps are capped at h.\n','    fine lists (start, end, h) windows in which steps are capped at h.\n    resume is a (steps, times, states) prefix to extend.\n')
r('    steps, times, states = [], [Q(0)], [X]\n','    steps, times, states = [], [Q(0)], [X]\n    if resume:\n        steps, times, states = (list(v) for v in resume)\n        t, X = times[-1], states[-1]\n')
r('''        while stops and t == stops[0]:''','''        while stops and stops[0] <= t:''')
r('// 40\n','// 1000\n')
r('tol, hmax = Q(1, 4000), Q(64)\n    steps, times, states = tube(m, x0, [], tol, hmax,','tol, hmax = Q(1, 100000), Q(64)\n    steps, times, states = tube(m, x0, [], Q(1, 4000), hmax,')
r('mids, mtimes, _ = tube(m, x0, [times[k + 2]], tol, hmax,','mids, mtimes, _ = tube(m, x0, [times[k + 2]], Q(1, 10000), hmax,')
r('''    def reach(t):
        return tube(m, x0, [t], tol, hmax, fine=windows)
''','''    prefix = tube(m, x0, [begin], tol, hmax, fine=windows)
    size = len(prefix[0])

    def reach(t, resume=prefix):
        return tube(m, x0, [t], tol, hmax, fine=windows, resume=resume)
''')
r('for r in s[-160:])','for r in s[size - 8:])')
r('''        s, _, st = reach(t)
        X = st[-1]
''','''        X = reach(t)[2][-1]
''')
r('steps, times, states = tube(m, x0, [t_safe, t_run], tol, hmax, fine=windows)','steps, times, states = reach(t_run, reach(t_safe))')
r('Q(1, 256), biggest=Q(1, 2))','Q(1, 256), ratio=near, biggest=Q(1, 2))',2)
r('    unit = Q(1, 4)\n','    unit, near = Q(1, 4), Q(1, 8)\n')
open(p,'w').write(s)
