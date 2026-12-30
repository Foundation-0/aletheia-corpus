from pathlib import Path
def edit(file,replacements):
    s = (Path('runs/baseline')/file).read_text()
    for a,b in replacements:
        if a not in s: raise ValueError(a)
        s=s.replace(a,b)
    (Path('runs/edits')/file).write_text(s)
edit("verify_wave2_exact.py",[
("CANDIDATE_CONJECTURES_WAVE2_REPORT.md","CONJECTURES_WAVE2_REPORT.md"),
("        return int(tok)","        need(len(tok) <= 64, 'json: integer too long')\n        return int(tok)"),
('    need(re.fullmatch(_RAT_RE, s)', '    need(len(s) <= 128, "rational too long")\n    need(re.fullmatch(_RAT_RE, s)'),
('need(all(v >= 0 for v in e), "%s: negative exponent"', 'need(all(0 <= v <= 4 for v in e), "%s: exponent out of range"'),
('    return (num, den)\n\n\ndef rf_eq', '''    need(max(len(num), len(den)) <= 4 and len(u_gcd(num, den)) == 1,
         "%s: expected reduced example of degree at most three" % where)
    return (num, den)


def rf_eq'''),
("    # 7 vars: P Q g0 g1 g2 f-free ; embed A,B into 7 vars","    # Embed A, B in five variables P, Q, g0, g1, g2."),
('g(n+j) = s^j f(n+j)', 'g(n+j) = s^(n+j) f(n+j)'),
('>= PROTO["min_', '== PROTO["fixed_'),('"min_', '"fixed_'),
(' too small"', ' protocol mismatch"'),('tail: too few trials','tail: protocol mismatch'),('sums: too shallow','sums: protocol mismatch'),
('    need([obj(e, list(e.keys()), "ex")["name"] if type(e) is dict else None for e in exs]', '''    need([e.get("name") if type(e) is dict else None for e in exs]'''),
('        n0 = jint(e["n_start"]', '''        # Bind the examples before any integer-root enumeration.
        expected_q = {"E1": ([-53, 2], [27, 54]), "E2": ([-53, 18], [27, 486]),
                      "E3": ([-9, -7, 1], [27, 54, 27])}
        need(P == ([2, -1], [3, 3]) and Q == expected_q[nm], nm + ": P or Q changed")
        n0 = jint(e["n_start"]'''),
('need(Lam > 0 and K > 0, "E1: Lambda, K must be > 0")','need(Lam == K == 1, "E1: expected Lambda = K = 1")'),
('must be the true ones up to a','must be the primitive'),
('positive constant and have nonnegative coefficients','integer ones and have nonnegative coefficients'),
('cl = u_trim([rat(v, key) for v in jlist(e[key], key)])','cl = [rat(v, key) for v in jlist(e[key], key)]\n                need(cl == u_trim(cl), "E1: padded certificate")'),
('    need(len(runs) >= 4, "orbit: too few runs")','''    expected = [[1, 1, 1], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 2, 3], [3, -1, 2]]
    need(len(runs) == len(expected), "orbit: run count")'''),
('        inits.append(init)','        need(init == expected[len(inits)], "orbit: wrong initial triple")\n        inits.append(init)'),
('    with open(path, "rb") as fh:\n        raw = fh.read()\n    try:', '''    if len(argv) > 2:
        print("REJECT usage: verify_wave2_exact.py [certificate.json]")
        return 1
    try:
        with open(path, "rb") as fh:
            raw = fh.read(65537)
        need(len(raw) <= 65536, "oversize certificate")'''),
('except (Reject, UnicodeDecodeError) as ex:', 'except (Reject, UnicodeDecodeError, OSError) as ex:')])
edit('independent_recheck.py',[
('        raw = fh.read()', '''        raw = fh.read(65537)
    if len(raw) > 65536:
        raise SchemaError('oversize certificate')'''),
("    if re.fullmatch(RAT_RE, x) is None:", "    if len(x) > 128 or re.fullmatch(RAT_RE, x) is None:"),
("    seen = set()\n    out = {}", "    previous = None\n    out = {}"),
("""        if exps in seen:
            raise SchemaError('%s: duplicate monomial %r' % (tc, exps))
        seen.add(exps)""","""        if previous is not None and exps >= previous:
            raise SchemaError('%s: expected descending distinct terms' % tc)
        previous = exps"""),
("""    if not lst:
        raise SchemaError('%s: empty coefficient list' % ctx)""","""    if not 1 <= len(lst) <= 4 or lst[-1] == '0':
        raise SchemaError('%s: wrong length or padded coefficients' % ctx)"""),
('    return RF(Poly.from_coeffs(num, v), Poly.from_coeffs(den, v))',"""    if len(ucl_gcd_monic(num, den)) != 1:
        raise SchemaError('%s: common polynomial factor' % ctx)
    return RF(Poly.from_coeffs(num, v), Poly.from_coeffs(den, v))"""),
("    c['target'] = req_str(raw['target'], 'target')","""    c['target'] = req_str(raw['target'], 'target')
    if c['target'] != 'Hagihara arXiv:2611.10920v2 Conjecture 3.3, case (II-2): p0=-1/3, p1>0':
        raise SchemaError('unexpected statement')"""),
("    rt = req_dict(raw['rate']", """    parameters = (c['lb_depth'], c['lb_trials'], c['lb_seed'], c['lb_sym'],
                  c['tl_depth'], c['tl_trials'], c['tl_seed'], c['check_upto'], c['series_depth'])
    if parameters != (60, 8, 20261230, 6, 50, 8, 4242, 300, 40):
        raise SchemaError('unexpected verification parameters')

    rt = req_dict(raw['rate']"""),
("        d['role'] = req_str(e['role'], ctx + '.role')","""        d['role'] = req_str(e['role'], ctx + '.role')
        if d['role'] != ('theorem_applies', 'control_hagihara_success',
                         'trap_A_negative_but_a_negative')[idx]:
            raise SchemaError(ctx + ': wrong role')"""),
("        d['a_closed'] = parse_rf", """        for fn, spec in [(d['P'], SPEC_P), (d['Q'], SPEC_Q[want])]:
            if fn.num != spec.num or fn.den != spec.den:
                raise SchemaError(ctx + ': coefficients differ from spec')
        d['a_closed'] = parse_rf"""),
("""    if not runs:
        raise SchemaError('orbit.runs: empty')""", """    initials = ((1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 3), (3, -1, 2))
    if len(runs) != len(initials) or c['nmax'] != 300:
        raise SchemaError('wrong orbit coverage')"""),
("        c['runs'].append(rr)", """        if tuple(rr['init']) != initials[j]:
            raise SchemaError(ctx + ': initial vector mismatch')
        c['runs'].append(rr)""")])
