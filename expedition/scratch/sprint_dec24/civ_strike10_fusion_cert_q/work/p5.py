p='fusion_cert_engine.py';s=open(p).read()
s=s.replace('''            for k in range(1, 9):
                term = [Q((sum(p * x for p, x in zip(r, term)) / (k << e)).__round__())
                        for r in field] + [Q(0), Q(0)]
                series.append(sum(p * x for p, x in zip(row, term)))
''','''            for k in range(1, 13):
                term = [(sum(p * x for p, x in zip(r, term)) >> (SHIFT + e)) // k
                        for r in field] + [0, 0]
                series.append(sum(p * x for p, x in zip(line, term)) >> SHIFT)
''').replace("            term, series = [Q(x) for x in v], []\n","            term, series = v, []\n").replace('''        field = self.field(closed)
        low = high = 0
''','''        field = self.fixed[closed]
        line = [fix(x) for x in row]
        low = high = 0
''').replace("self.gauge(state, [fix(x) for x in row])\n        slack = fix(Q(1, 10**5))","self.gauge(state, line)\n        slack = fix(Q(1, 50000))")
s=s.replace('''        self.lift = ''','''        self.fixed = {c: [[fix(v) for v in r] for r in self.field(c)] for c in (False, True)}
        self.lift = ''')
a=s.index("        def inside(z):");b=s.index("        worst = after\n")
s=s[:a]+'''        def inside(z, b):
            return all(quad(outer, (z, b, c)) < Q(9999, 10000) for c in x)

        def face(b):
            """Highest grid displacement inside at wall field b."""
            middle = -(outer[0][1] * b + outer[0][2] * x[0]) / outer[0][0]
            lo, hi = (middle * MESH).__round__(), MESH
            if not inside(Q(lo, MESH), b):
                raise Unproved("entry strip is empty at step " + str(steps))
            while hi - lo > 1:
                mid = (lo + hi) // 2
                lo, hi = (mid, hi) if inside(Q(mid, MESH), b) else (lo, mid)
            return Q(lo, MESH)
        ends = [face(b) for b in w]

        def edge(strip, b):
            (b0, b1), (z0, z1) = strip
            return z0 + (z1 - z0) * (b - b0) / (b1 - b0)
        if previous is None:
            depth = max(ends)
        else:
            shared = (previous[0][0], w[1])
            depth = max(max(edge((w, ends), b) - edge(previous, b) for b in shared), Q(0))
            depth = Q((depth * MESH).__floor__() + 1, MESH)
        if not all(inside(z - depth, b) for z, b in zip(ends, w)):
            raise Unproved("entry strips do not overlap at step " + str(steps))
        previous = (w, ends)
        faces.append([depth] + ends)
'''+s[b:]
s=s.replace("if slow.hull(worst)[0][1] <= face:","if slow.hull(worst)[0][1] <= min(ends):").replace("    faces, steps = [], 0\n","    faces, steps, previous = [], 0, None\n")
open(p,'w').write(s)
p='check_fusion_certificate.py';s=open(p).read()
s=s.replace("ROWS = 9","ROWS = 14")
s=s.replace("    faces = [interval(row) for row in listing(faces)]\n","    faces = [vector(row) for row in listing(faces)]\n")
a=s.index("    clock, previous = Fraction(0), None");b=s.index("        worst, previous = after, face\n")
s=s[:a]+'''    clock, previous = Fraction(0), None
    need(faces, "entry strip is missing")
    for depth, near, far in faces:
        after = slow.move(slow.propagator("free", exponent), worst.c + [held, ONE], worst)
        quick = fast.move(fast.propagator("free", exponent), quick.c + [held, ONE], quick)
        w = (quick.bounds([0, 1, 0])[0], worst.bounds([0, 1, 0])[1])
        x = (after.bounds([0, 0, 1])[0], worst.bounds([0, 0, 1])[1])
        need(w[0] < w[1] and x[0] < x[1], "comparison ranges are inverted")
        need(worst.bounds([1, 0, 0])[0] + after.bounds([0, 1, 0])[0] > 0,
             "comparison field changes sign")
        # The strip lies between the affine edge z = edge(w) and edge(w) - depth.
        need(depth > 0 and near > 0 and far > 0,
             "full voltage could change sign outside the ellipsoid")
        need(all(form(outer, (z - cut, b, c)) <= 1 for z, b in ((near, w[0]), (far, w[1]))
                 for cut in (0, depth) for c in x), "entry strip leaves the outer ellipsoid")
        strip = (w[0], near, (far - near) / (w[1] - w[0]))
        if previous is None:
            need(max(near, far) <= depth, "entry strip misses the origin")
        else:
            need(previous[0] <= w[1], "wall field ranges do not overlap")
            need(all(edge(strip, b) - depth <= edge(previous, b) for b in (previous[0], w[1])),
                 "entry strip has a gap")
        lowest = min(near, far)
'''+s[b:].replace("worst, previous = after, face\n","worst, previous = after, strip\n",1).replace("need(top <= previous, \"worst","need(top <= lowest, \"worst",1)
s=s.replace('''def recovery_upgrade(''','''def edge(strip, b):
    start, height, slope = strip
    return height + slope * (b - start)


def recovery_upgrade(''')
open(p,'w').write(s)
