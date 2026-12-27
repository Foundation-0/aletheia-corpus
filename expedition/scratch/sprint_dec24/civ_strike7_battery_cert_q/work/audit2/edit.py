import json,pathlib,pprint
p=pathlib.Path('deliverable/check_battery_certificate.py')
s=p.read_text()
def sub(a,b):
 global s
 if s.count(a)!=1:raise ValueError(a)
 s=s.replace(a,b)
# Compact plain-data contract. Keep independent of certificate files at runtime.
statements={f.stem:json.loads(f.read_bytes())['statement'] for f in sorted(p.parent.glob('certificates/*.json'))}
rates={}; samples={}; scenarios={}; claims={}
for name,st in statements.items():
 samples[name]=list(dict.fromkeys(r['T'] for r in st['rate_brackets_per_s']))
 scenarios[name]=st['scenario']; claims[name]=st['claims']
 for r in st['rate_brackets_per_s']:
  pair=(r['lower'],r['upper'])
  if rates.setdefault(r['T'],{}).setdefault(r['reaction'],pair)!=pair:raise ValueError()
cell=st['cell']
def table(n,o):
 return n+' = '+pprint.pformat(o,width=96,sort_dicts=False)+'\n\n'
section='''# Literal data for the five published questions, independent of digest pins.
# Never read these from an input certificate. Rows follow the cell reaction order.
'''+table('REVIEWED_CELL',cell)+table('SCENARIOS',scenarios)+table('CLAIMS',claims)+table('SAMPLES',samples)+table('BRACKETS',{t:tuple(r.values()) for t,r in rates.items()})+'''
def check_contract(kind, st):
    # Schema, version, kind, constants and thresholds are checked separately.
    rows = [{"reaction": rx["name"], "T": t, "lower": lo, "upper": hi}
            for t in SAMPLES[kind]
            for rx, (lo, hi) in zip(REVIEWED_CELL["reactions"], BRACKETS[t])]
    if (st["cell"] != REVIEWED_CELL or st["scenario"] != SCENARIOS[kind]
            or st["claims"] != CLAIMS[kind] or st["rate_brackets_per_s"] != rows):
        raise BindingMismatch("different data or claims from the published study")


'''
sub('def verify_bytes(raw, bound=True, expected=None):',section+'def verify_bytes(raw, bound=True, expected=None):')
sub('    VERIFY[kind](st, proof, C, rad, kin)\n','''    VERIFY[kind](st, proof, C, rad, kin)
    check_contract(kind, st)
    # Even without trusted pins, the supplied checksum must describe this file.
    if not bound and digest_of(st) != tag:
        raise BindingMismatch("incorrect statement checksum")
''')
sub('skip digest checks and test the mathematics alone','skip trusted digest pins, retain literal contract and checksum')
sub('    try:\n        doc = json.loads', '''    # No permitted string contains literal structural punctuation. Counting
    # it even inside malformed strings bounds allocation before json.loads.
    if sum(raw.count(c) for c in b"[]{},") > 100000:
        raise SchemaReject("too many JSON elements")
    depth = 0
    for m in re.finditer(rb"[][{}]", raw):
        depth += 1 if m[0] in (b"[", b"{") else -1
        if not 0 <= depth <= 16:
            raise SchemaReject("invalid JSON depth")
    try:
        doc = json.loads''')
sub('    for row in listing(rows):\n        name, T, low, high', '''    if len(listing(rows)) > 12:
        raise SchemaReject("too many rate brackets")
    for row in rows:
        name, T, low, high''')
sub('        need(low <= inner_low and inner_high <= high,','''        need((name, T) not in seen, "duplicate rate bracket")
        need(0 < low <= inner_low and inner_high <= high,''')
sub('        clock += h','''        clock += h
        if clock.denominator.bit_length() > 256:
            raise SchemaReject("time grid too fine")''')
sub('        elapsed += (Tb - Ta) / rate','''        # Sum upper bounds on a common grid. Exact sums of unrelated
        # denominators can grow by thousands of bits per segment.
        duration = (Tb - Ta) / rate
        elapsed += Fraction(ceil_ratio(duration.numerator * GRID, duration.denominator), GRID)''')
sub('    need(T0 + max(net, 0) / -slope <= peak,','    need(T0 + max(net, 0) / -slope < peak,')
sub('    times, states, _ = verify_tube(chain, [T0] + [Fraction(0)] * kin.count, tube)','''    times, states, boxes = verify_tube(chain, [T0] + [Fraction(0)] * kin.count, tube)
    need(all(b[0][1] < point for b in boxes), "restoration may precede the corridor")''')
sub('    need(entry[0] == point,','    need(entry[0] == point and point > ONSET,')
sub('    need(below <= safe, "onset time lies outside the tube")','''    need(all(b[0][1] < RUNAWAY for b in boxes), "runaway may precede the corridor")''')
sub('            need(hottest <= peak,','            need(max(rest, hottest) < peak,')
sub('    times, states, _ = verify_tube(chain, start, tube)','''    times, states, boxes = verify_tube(chain, start, tube)
    need(all(b[1][1] < RUNAWAY for b in boxes), "runaway may precede the corridor")''')
p.write_text(s)
p=p.with_name('battery_cert_engine.py');s=p.read_text()
sub('    key = (theta, temp, upper)','''    if temp <= 0 or not 0 <= theta * ONE <= 400 * temp or prefactor <= 0:
        raise SearchFailure("unsupported Arrhenius data")
    key = (theta, temp, upper)''')
sub('        _EXP[key] = (_exp_neg_reduced(max(r, 0), upper), n)','''        if not 0 <= r < ONE:
            raise SearchFailure("argument reduction failed")
        _EXP[key] = (_exp_neg_reduced(r, upper), n)''')
sub('        got = attempt(model, X, up(cur)) if cur.denominator & (cur.denominator - 1) == 0 else None','''        got = attempt(model, X, up(cur)) if ONE % cur.denominator == 0 else None''')
sub('        elapsed += dT * C / net','''        else:
            raise SearchFailure("corridor refinement exhausted")
        elapsed += dT * C / net''')
sub('            unit = Q(1)\n','''            if lo <= 0 or hi < lo:
                raise SearchFailure("rate cannot be resolved on this grid")
            unit = Q(1)
''')
sub('    below = max(t for t, s in zip(times[1:], steps) if Q(s["enclosure"][0][1]) < ONSET)','''    below = Q(0)
    for t, step in zip(times[1:], steps):
        if Q(step["enclosure"][0][1]) >= ONSET:
            break
        below = t''')
sub('    claim = {"label": label,','''    else:
        raise SearchFailure("firewall ceilings did not settle")
    claim = {"label": label,''')
p.write_text(s)
