p='deliverable/check_battery_certificate.py'; s=open(p).read()
def r(a,b,c=1):
    global s
    if s.count(a)!=c: raise SystemExit("count %d: %s"%(s.count(a),a[:70]))
    s=s.replace(a,b)
r('        if end <= below:\n','        if begin < below:  # includes a step that only partly precedes it\n')
r('    for begin, end, box in zip(times, times[1:], boxes):','    for begin, box in zip(times, boxes):')
# K1: corridor before tube
tube1='''    chain = Chain(C, rad, kin, 1, hA, Ta, P, Fraction(0), ())
    times, states, _ = verify_tube(chain, [T0] + [Fraction(0)] * kin.count, tube)
    need(first_after(times, states, 0, ONSET) <= onset, "onset time claim not implied")
'''
r(tube1,'')
r('''    enters(entry, states[-1][0], states[-1][1:])
    need(entry[0] <= point, "corridor starts above the no-return temperature")
    need(times[-1] + extra <= runaway, "runaway time claim not implied")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
''','''    need(entry[0] <= point, "corridor starts above the no-return temperature")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
'''+tube1+'''    enters(entry, states[-1][0], states[-1][1:])
    need(times[-1] + extra <= runaway, "runaway time claim not implied")
''')
# K3
c3='''    entry, extra, slowest, final = verify_corridor(corridor, C, rad, kin, Ta,
                                                   [(point, on, P)])
    need(entry[0] == point, "no-return temperature misreported")
'''
r(c3,'')
r('''    enters(entry, states[-1][0], states[-1][1:])
    need(extra <= delay, "runaway delay claim not implied")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
''','''    enters(entry, states[-1][0], states[-1][1:])
''')
r('''    chain = Chain(C, rad, kin, 1, off, Ta, P, Fraction(0), ())
''',c3+'''    need(extra <= delay, "runaway delay claim not implied")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
    chain = Chain(C, rad, kin, 1, off, Ta, P, Fraction(0), ())
''')
# K4
c4='''    entry, extra, slowest, final = verify_corridor(corridor, C, rad, kin, Ta,
                                                   [(point, hA + 2 * G, P)])
    need(entry[0] == point and point > ONSET, "no-return temperature misreported")
'''
r(c4,'')
r('''    need(times[-1] + extra <= runaway, "runaway time claim not implied")
    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")


def firewall_case''','''    need(times[-1] + extra <= runaway, "runaway time claim not implied")


def firewall_case''')
r('''    chain = Chain(C, rad, kin, n, hA, Ta, P, G, (0,))
''',c4+'''    need(0 < slow <= slowest and 0 < last <= final, "escape rate claim not implied")
    chain = Chain(C, rad, kin, n, hA, Ta, P, G, (0,))
''')
open(p,'w').write(s)
