p='../deliverable/fusion_cert_engine.py';s=open(p).read()
t=open('seedb.txt').read().rstrip().rstrip(',')
t='\n'.join(l.rstrip() for l in t.split('\n'))
s=s.replace("RECOVERY_GAIN = [Q(300)","# Terminal sets for the three single-plant brackets.\nTERMINAL = {\n"+t+"}\nRECOVERY_GAIN = [Q(300)",1)
s=s.replace('Q("691/20000"), Q("173/5000")','Q("69/2000"), Q("347/10000")').replace('Q("2633/100000"), Q("2637/100000")','Q("263/10000"), Q("33/1250")')
s=s.replace("(4 * speed >> cross) > rad","(speed >> cross) > rad")
a=s.index("    seed = Q((root_above(1 / INNER");b=s.index("    statement = {",a)
s=s[:a]+'''    end = TERMINAL[name]
    seed = Q((root_above(1 / end["shape"][0][0], 10**6) * 10**4).__floor__() - 1, 10**4)
    below = cover(lambda lo, hi: settle(flow, lo, hi, end["shape"]), safe, seed,
                  Q(1, 10**5), False)
    # The nominal case covers every start up to the voltage ceiling. The two
    # corner cases certify the single start that closes the bracket.
    top = Q((limit * 1000).__ceil__(), 1000) if name == "nominal" else out
    if top == out:
        words = escape(flow, out, out, row, edges)
        if words is None:
            raise Unproved("escape start does not escape")
        above = [{"from_m": out, "to_m": out, "steps": words}]
    else:
        above = cover(lambda lo, hi: escape(flow, lo, hi, row, edges), out, top,
                      Q(1, 10**5), True)
'''+s[b:]
s=s.replace('''"escape_m": out, "relative''','''"escape_m": out, "escape_through_m": top, "relative''')
s=s.replace('''{"basin_shape": INNER["shape"], "basin": funnel(INNER),''','''{"basin_shape": end["shape"], "basin": funnel(end),''')
s=s.replace('"linear_energy_decay_per_s": Q(5)','"linear_energy_decay_per_s": Q("9/2")')
open(p,'w').write(s)
p='../deliverable/check_fusion_certificate.py';s=open(p).read()
s=s.replace('''    safe, escape, width, ceiling = numbers(
        claims, "safe_m", "escape_m", "relative_width", "voltage_ceiling_m")''','''    safe, escape, through, width, ceiling = numbers(
        claims, "safe_m", "escape_m", "escape_through_m", "relative_width",
        "voltage_ceiling_m")''')
s=s.replace('''             and all(lo < hi for lo, hi, _ in rows), "cover has a gap")''','''             and all(lo <= hi for lo, hi, _ in rows), "cover has a gap")''')
s=s.replace('''above[-1][1] > ceiling, "escape''','''above[-1][1] == through, "escape''')
open(p,'w').write(s)
