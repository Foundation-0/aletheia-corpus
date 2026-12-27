from pathlib import Path
p=Path('deliverable/fusion_cert_engine.py')
s=p.read_text().replace('Q("31/625")','Q("247/5000")')
s=s.replace('    lo, hi = 0, digits * 10','''    if square < 0 or digits <= 0:
        raise Unproved("invalid root request")
    if not square:
        return Q(0)
    lo, hi = 0, digits
    while Q(hi, digits)**2 < square:
        hi *= 2''')
s=s.replace('        self.lift = gain[2].__floor__()', '''        self.bias = fix(gain[0] * push)
        self.lift = gain[2].__floor__()
        self.series = {}''')
i=s.index('        line = [fix(x) for x in row]')
j=s.index('        mid, rad = self.gauge(state, line)',i)
s=s[:i]+'''        line = tuple(fix(x) for x in row)
        key = (closed, line, e)
        if key not in self.series:
            coeffs, a = [], line
            for k in range(1, 15):
                a = tuple((sum(v * x for v, x in zip(col, a)) >> (SHIFT + e)) // k
                          for col in zip(*field))
                coeffs.append(a)
            self.series[key] = coeffs
        c, generators, box = state
        y = c + [u, UNIT]
        rest = 0
        for k, a in enumerate(self.series[key]):
            centre = sum(p * x for p, x in zip(a, y))
            radius = sum(abs(sum(p * v for p, v in zip(a, g))) for g in generators)
            radius += sum(abs(p) * v for p, v in zip(a, box))
            if k:
                rest += abs(centre) + radius
            else:
                first = centre, radius
        low = (first[0] - first[1] - rest) >> SHIFT
        high = (first[0] + first[1] + rest) >> SHIFT
'''+s[j:]
s=s.replace('self.gauge(state, self.rate)[0] - clip','self.gauge(state, self.rate)[0] + self.bias - clip')
s=s.replace('        ulo, uhi = -self.limit, self.limit','''        # Include K_z d and the change in K A y over the step. This is a
        # search estimate only. The checker proves containment separately.
        turn += self.bias
        size = [abs(c) + b + sum(abs(g[i]) for g in state[1])
                for i, (c, b) in enumerate(zip(state[0], state[2]))] + [self.limit, UNIT]
        speed = [sum(abs(v) * a for v, a in zip(row, size)) >> SHIFT
                 for row in self.fixed[False]]
        wobble += (2 * sum(abs(v) * a for v, a in zip(self.rate, speed))) >> (SHIFT + e)
        ulo, uhi = -self.limit, self.limit''')
s=s.replace('            pad = fix(Q(400, 4**e))','            pad = 100')
s=s.replace('            width /= 2','            width = width / Q(2)').replace('width = Q((width * 10**6).__round__(), 10**6)','width = max(Q(1, 10**7), Q((width * 10**6).__round__(), 10**6))')
s=s.replace('    return all(quad(shape, (z, w, x)) <= level for z in hull[0] for w in hull[1] for x in hull[2])','''    return all(quad(shape, (z, w, x)) <= level for z in hull[0] for w in hull[1] for x in hull[2])''')
p.write_text(s)
