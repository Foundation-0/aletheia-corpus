p='deliverable/battery_cert_engine.py'; s=open(p).read()
def r(a,b,c=1):
    global s
    if s.count(a)!=c: raise SystemExit("count %d: %s"%(s.count(a),a[:60]))
    s=s.replace(a,b)
r('def tube(model, x0, stops, tol, hmax, done=None, hmin=Q(1, 256)):\n    """Integrate through the sorted stop times, or until done(state)."""',
  'def tube(model, x0, stops, tol, hmax, done=None, hmin=Q(1, 256), fine=()):\n    """Integrate through the sorted stop times, or until done(state).\n\n    fine lists (start, end, h) windows in which steps are capped at h.\n    """')
r('    stops = list(stops)\n    tol = up(tol)\n','    stops = sorted(set(stops) | {v for a, b, _ in fine for v in (a, b)})\n    if not done:\n        stops = [v for v in stops if v <= last]\n    tol = up(tol)\n')
r('    X = [enc(v) for v in x0]\n    t, h = Q(0), Q(1)\n','    X = [enc(v) for v in x0]\n    t, h = Q(0), Q(1)\n    last = max(stops) if stops else None\n')
r('        cur = min(h, stops[0] - t) if stops else h\n','        cur = min(h, stops[0] - t) if stops else h\n        for a, b, cap in fine:\n            if a <= t < b:\n                cur = min(cur, cap)\n        allowed = tol + max(x[1] - x[0] for x in X[:model.n]) // 40\n')
r('got[2] > tol:','got[2] > allowed:')
r('got[2] * 7 < tol and h < hmax','got[2] * 7 < allowed and h < hmax and cur == h')
# funnel stages
r('def funnel(start, zeta, loss, Ta, P, first, ratio=Q(1, 6), biggest=Q(1)):\n    """Escape corridor from temperature start to RUNAWAY."""',
  'def funnel(start, zeta, stages, Ta, first, ratio=Q(3, 8), biggest=Q(1)):\n    """Escape corridor from temperature start to RUNAWAY.\n\n    stages lists (from temperature, loss conductance, heat) in rising order.\n    """')
r('''    def cool(T):
        return loss * (T - Ta) + rad * (T**4 - Ta**4) - P
''','''    def cool(T, stage):
        return stage[1] * (T - Ta) + rad * (T**4 - Ta**4) - stage[2]
''')
r('        dT = min(dT, RUNAWAY - T)\n','        stage = [s for s in stages if s[0] <= T][-1]\n        end = min([s[0] for s in stages if s[0] > T] + [RUNAWAY])\n        dT = min(dT, end - T)\n')
r('heat(T, zb) - cool(Tb)','heat(T, zb) - cool(Tb, stage)'); r('heat(T, z) - cool(T)','heat(T, z) - cool(T, stage)')
r('net > here * (1 - ratio) * Q(3, 4)','net > here * (1 - ratio)')
r('        rate = net / C\n        slowest = rate if slowest is None else min(slowest, rate)\n','        rate = net / C\n        if stage is stages[-1]:\n            slowest = rate if slowest is None else min(slowest, rate)\n')
# linear
r('    esc = Q(440)\n    steps, times, states = tube(m, [T0, 0, 0, 0, 0], [], Q(1, 2000), Q(512),',
  '    esc, point = Q(380), Q(430)\n    steps, times, states = tube(m, [T0, 0, 0, 0, 0], [], Q(1, 20000), Q(512),')
r('funnel(entry, zeta, hA_max, Ta, Q(0), Q(1, 8))','funnel(\n        entry, zeta, [(entry, hA, P), (point, hA_max, Q(0))], Ta, Q(1, 8), ratio=Q(1, 5))')
r('''                   "no_return_from_K": str(entry),
                   "escape_rate_at_least_K_per_s": str(round_to(slow, Q(1, 1000), False)),
                   "rate_at_runaway_at_least_K_per_s": str(round_to(last, Q(1), False))},
        "rate_brackets_per_s": rate_brackets([T0''','''                   "no_return_from_K": str(point),
                   "escape_rate_at_least_K_per_s": str(round_to(slow, Q(1, 1000), False)),
                   "rate_at_runaway_at_least_K_per_s": str(round_to(last, Q(1), False))},
        "rate_brackets_per_s": rate_brackets([T0''')
# outage
r('funnel(entry, zeta, on, Ta, P, Q(1, 256), biggest=Q(1, 2))','funnel(entry, zeta, [(entry, on, P)], Ta, Q(1, 256), biggest=Q(1, 2))',2)
r('''    def reach(t):
        return tube(m, x0, sorted({times[k - 2], t}), tol, hmax)
''','''    cross = [i for i, s in enumerate(steps) if Q(s["enclosure"][0][1]) >= ONSET][0]
    windows = [(times[cross - 1], times[cross + 2], Q(1)), (times[k - 3], times[k + 3], Q(1, 4))]

    def reach(t):
        return tube(m, x0, [t], tol, hmax, fine=windows)
''')
r('for r in s[-8:])','for r in s[-160:])')
r('''    lo = times[k - 1]
    lo, hi = int(lo / unit), int(lo / unit) + 120''','''    lo = times[k - 2]
    lo, hi = int(lo / unit), int(times[k + 3] / unit)''')
r('a, b = lo, lo + 160','a, b = lo, int(times[k + 3] / unit)')
r('tube(m, x0, sorted({times[k - 2], t_safe, t_run}), tol, hmax)','tube(m, x0, [t_safe, t_run], tol, hmax, fine=windows)')
# pack
r('[], Q(1, 100), Q(16),','[], Q(1, 1000), Q(16),')
r('funnel(entry, zeta, hA + 2 * G, Ta, P, Q(1, 8))','funnel(entry, zeta, [(entry, hA + 2 * G, P)], Ta, Q(1, 8))')
open(p,'w').write(s)
