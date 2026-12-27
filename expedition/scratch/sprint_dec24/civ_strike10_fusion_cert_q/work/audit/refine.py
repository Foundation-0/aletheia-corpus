from pathlib import Path
p=Path("check_fusion_certificate.py")
s=p.read_text().replace('    if len(out) > MAX_STEPS:', '''    if sum(mode == "M" for mode, _ in out) > 48:
        raise SchemaReject("too many mixed steps")
    if len(out) > MAX_STEPS:''')
s=s.replace('    return [[growth, growth, Fraction(0)],','    growth, wall, coil = map(Fraction, (growth, wall, coil))\n    return [[growth, growth, Fraction(0)],')
s=s.replace('    a = growth * wall /', '    growth, wall, coil = map(Fraction, (growth, wall, coil))\n    a = growth * wall /')
s=s.replace('    need(0 <= y < order + 2,','    y = Fraction(y)\n    need(0 <= y < order + 2,')
s=s.replace('        center = nearest((lo + hi) / 2)','        lo, hi = Fraction(lo), Fraction(hi)\n        need(lo <= hi, "initial interval reversed")\n        center = nearest((lo + hi) / 2)')
s=s.replace('    term = total = Fraction(1)','    need(ratio >= 0, "negative decay horizon")\n    term = total = Fraction(1)')
s=s.replace('    for index, (mode, exponent) in enumerate(saturated):','''    row = unstable_row(*plant)
    ceiling = voltage_ceiling(*plant, limit, d)
    for index, (mode, exponent) in enumerate(saturated):''')
s=s.replace('            need(clock >= after, "wall contact is earlier than stated")','''            need(clock >= after, "wall contact is earlier than stated")
            need(state.bounds(row)[0] > ceiling, "no positive escape before contact")''')
s=s.replace('    need(low >= gap or high <= -gap, "saturated trajectory does not reach the wall")','    need(low >= gap, "saturated trajectory does not reach the positive wall")')
s=s.replace('    return {"initial_displacement_m": start, "linear_peak_m": peak,\n            "wall_contact_by_s": by}', '''    return {"initial_displacement_m": start, "linear_peak_m": peak,
            "wall_contact_after_s": after, "wall_contact_by_s": by,
            "linear_energy_decay_per_s": rate}''')
s=s.replace('return {"displacement_radius_m": radius, "peak_displacement_m": peak}', 'return {"displacement_radius_m": radius, "peak_displacement_m": peak,\n            "residual_level": residual}')
s=s.replace('    for lo, hi, steps in below:\n        state = tube.start(lo, hi)\n        for mode, exponent in steps:\n            state, top = tube.step(state, mode, exponent)\n            need(top < gap, "safe trajectory may touch the wall")\n        need(corners_inside(state, shape), "safe tube does not end in the basin")\n','')
s=s.replace('    return {"safe_m": safe, "escape_m": escape, "relative_width": width}', '''    for lo, hi, steps in below:
        state = tube.start(lo, hi)
        for mode, exponent in steps:
            state, top = tube.step(state, mode, exponent)
            need(top < gap, "safe trajectory may touch the wall")
        need(corners_inside(state, shape), "safe tube does not end in the basin")
    return {"safe_m": safe, "escape_m": escape, "relative_width": width,
            "voltage_ceiling_m": ceiling}''')
s=s.replace('    return {"safe_m": safe, "gain_over_nominal": gains[2], "gain_over_adverse": gains[0],\n            "ceiling_fraction": share}', '''    # Escape comparisons require the bracket proofs. Only publish them
    # in the joint report once cross_check has checked those dependencies.
    return {"safe_m": safe, "peak_displacement_m": peak, "handover_by_s": by,
            "voltage_ceiling_m": ceiling, "ceiling_fraction": share}''')
s=s.replace('            report["statement_sha256"] = digest','            report["statement_sha256"] = digest')
s=s.replace('        verdict = "ACCEPT" if pinned else "ACCEPT_UNBOUND"','        report["certificate_sha256"] = hashlib.sha256(raw).hexdigest()\n        verdict = "ACCEPT" if pinned else "ACCEPT_UNBOUND"')
s=s.replace('                statements[report["kind"]] = json.loads(raw)["statement"]','                statements[report["kind"]] = decode(raw)[1]')
s=s.replace('    if args.all:\n        agreement', '    joint = args.all or len(reports) == len(KINDS)\n    if joint:\n        agreement').replace('        if len(reports) == len(KINDS):','        if len(reports) == len(KINDS) and worst in ("ACCEPT", "ACCEPT_UNBOUND"):')
s=s.replace('                agreement = "PASS"','''                agreement = "PASS"
                summary["gain_over_baseline"] = {
                    k: v for k, v in statements["recovery_upgrade"]["claims"].items()
                    if k.startswith("gain_over_")}''').replace('        if args.all:\n            print("agreement"', '        if joint:\n            print("agreement"')
s=s.replace('        self.rows.append((rows, slack))','        self.rows.append((rows, up(slack)))')
s=s.replace('            mid = sum(a * b for a, b in zip(row, y))\n            rad = (sum(abs(sum(a * b for a, b in zip(row, g))) for g in s.g)\n                   + sum(abs(a) * b for a, b in zip(row, s.r)))','''            a, b, c, d, e = row
            mid = a*y[0] + b*y[1] + c*y[2] + d*y[3] + e*y[4]
            rad = (sum(abs(a*x + b*w + c*z) for x, w, z in s.g)
                   + abs(a)*s.r[0] + abs(b)*s.r[1] + abs(c)*s.r[2])''')
s=s.replace('        rest += fuzz\n        extra = slack * max(Fraction(m, ONE) / w for m, w in zip(magnitude, WEIGHT))\n        down = Fraction(first[0] - rest, ONE * ONE) - extra\n        rise = Fraction(first[1] + rest, ONE * ONE) + extra','''        # All weights are >= 1. Round the dual tail bound upwards on the
        # same grid and bound the weighted input norm by the plain maximum.
        rest += fuzz + slack * max(magnitude)
        down = Fraction(first[0] - rest, ONE * ONE)
        rise = Fraction(first[1] + rest, ONE * ONE)''')
s=s.replace('        self.cache = {}','''        self.turn = [sum(gain[i] * self.m[i][j] for i in range(3)) for j in range(3)]
        self.cache = {}''')
s=s.replace('        turn = [sum(self.gain[i] * self.m[i][j] for i in n) for j in n]','        turn = self.turn')
s=s.replace('        mid = sum(a * b for a, b in zip(row, self.c))\n        rad = (sum(abs(sum(a * b for a, b in zip(row, g))) for g in self.g)\n               + sum(abs(a) * b for a, b in zip(row, self.r)))\n        return Fraction(mid - rad) / ONE, Fraction(mid + rad) / ONE','''        a, b, c = row
        den = a.denominator * b.denominator * c.denominator
        a, b, c = (v.numerator * (den // v.denominator) for v in row)
        mid = a*self.c[0] + b*self.c[1] + c*self.c[2]
        rad = (sum(abs(a*z + b*w + c*x) for z, w, x in self.g)
               + abs(a)*self.r[0] + abs(b)*self.r[1] + abs(c)*self.r[2])
        return Fraction(mid - rad, den * ONE), Fraction(mid + rad, den * ONE)''')
s=s.replace('sum(abs(a*x + b*w + c*z) for x, w, z in s.g)','sum(abs(a*z + b*w + c*x) for z, w, x in s.g)')
s=s.replace('        def image(v):\n            return [sum(a * b for a, b in zip(row, v)) >> BITS for row in prop.phi]', '''        def image(v):
            z, w, x, u, one = v
            return [(a*z + b*w + c*x + d*u + e*one) >> BITS for a, b, c, d, e in prop.phi]''')
p.write_text(s)
