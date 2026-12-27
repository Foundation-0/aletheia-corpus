from pathlib import Path
p=Path("fusion_cert_engine.py")
s=p.read_text().replace('rests on that search: this program rebuilds every dependent quantity from the\nrational seeds, and the separate checker proves each inequality again.', '''rests on that search. Grid arithmetic here proposes schedules and faces.
Only the independent verifier establishes enclosures and inequalities.''')
s=s.replace('    rows = [list(r) + [b] for r, b in zip(m, rhs)]','    rows = [list(map(Q, r)) + [Q(b)] for r, b in zip(m, rhs)]')
s=s.replace('    return [[growth, growth, Q(0)]','    growth, wall, coil = map(Q, (growth, wall, coil))\n    return [[growth, growth, Q(0)]')
s=s.replace('    a = growth /','    growth, wall, coil, push = map(Q, (growth, wall, coil, push))\n    a = growth /')
s=s.replace('        spread = [[fix((hi - lo) / 2)','        lo, hi = Q(lo), Q(hi)\n        spread = [[fix((hi - lo) / 2)')
s=s.replace('        half = (uhi - ulo) // 2 + 1','        if ulo > uhi:\n            raise Unproved("empty voltage range in search")\n        half = (uhi - ulo) // 2 + 1')
s=s.replace('        for k, a in enumerate(self.series[key]):\n            centre = sum(p * x for p, x in zip(a, y))\n            radius = sum(abs(sum(p * v for p, v in zip(a, g))) for g in generators)\n            radius += sum(abs(p) * v for p, v in zip(a, box))','''        for k, (a, b, v, d, bias) in enumerate(self.series[key]):
            centre = a*y[0] + b*y[1] + v*y[2] + d*u + bias*UNIT
            radius = sum(abs(a*z + b*w + v*x) for z, w, x in generators)
            radius += abs(a)*box[0] + abs(b)*box[1] + abs(v)*box[2]''')
s=s.replace('    """Range of a row over a step from Taylor coefficients of the state."""','    """Estimate the row range for step selection."""')
s=s.replace('def cover(attempt, start, stop, width, forward):\n    """Tile an interval, starting at the critical end, with adaptive widths."""','def cover(attempt, start, stop, width):\n    """Tile downwards from the safe endpoint with adaptive widths."""')
s=s.replace('    while edge != stop:\n        far = min(stop, edge + width) if forward else max(stop, edge - width)\n        words = attempt(min(edge, far), max(edge, far))','''    if not start > stop or width <= 0:
        raise Unproved("invalid cover request")
    while edge != stop:
        far = max(stop, edge - width)
        words = attempt(far, edge)''')
s=s.replace('        tiles.append({"from_m": min(edge, far), "to_m": max(edge, far), "steps": words})','''        if len(tiles) >= 400:
            raise Unproved("cover exceeds tile budget")
        tiles.append({"from_m": far, "to_m": edge, "steps": words})''')
s=s.replace('    return tiles if forward else tiles[::-1]','    return tiles[::-1]').replace('                  Q(1, 10**5), False)','                  Q(1, 10**5))')
s=s.replace('    return str(value)\n\n\ndef witness','''    if type(value) not in (str, int, Q):
        raise Unproved("unexpected certificate value")
    return str(value)


def witness''')
s=s.replace('        path.write_text(json.dumps(doc, sort_keys=True, indent=1) + "\\n", encoding="ascii")','        path.write_bytes((json.dumps(doc, sort_keys=True, indent=1) + "\\n").encode("ascii"))')
p.write_text(s)
