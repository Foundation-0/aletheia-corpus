p='deliverable/mutation_tests.py'; s=open(p).read()
def r(a,b,c=1):
    global s
    if s.count(a)!=c: raise SystemExit("count %d: %s"%(s.count(a),a[:70]))
    s=s.replace(a,b)
r('''def truncate_outage(doc):''','''def pull(path, face):
    """Move one face of a well-formed interval to its midpoint."""
    def edit(doc):
        node = doc["proof"]
        for key in path:
            node = node[key]
        node[face] = str((Fraction(node[0]) + Fraction(node[1])) / 2)
    return edit


def shrink_enclosure(doc):
    """End the a priori box where the step ends, leaving no room to move."""
    step = doc["proof"]["tube"][40]
    step["enclosure"][0][1] = step["next"][0][0]


def truncate_outage(doc):''')
r('''    proof(k, "upper temperature face pulled in", T + ("next", 0, 1), shift("-1/1000"))
    proof(k, "lower temperature face pulled in", T + ("next", 0, 0), shift("1/1000"))
    proof(k, "upper reactant face pulled in", T + ("next", 1, 1), shift("-1/100000"))
    proof(k, "enclosure too small", T + ("enclosure", 0, 1), shift("-1/2"))
    proof(k, "enclosure misses the start", T + ("enclosure", 0, 0), shift("2"),
          (MATH, SCHEMA))
''','''    add(k, "proof", "upper temperature face pulled in", pull(T + ("next", 0), 1))
    add(k, "proof", "lower temperature face pulled in", pull(T + ("next", 0), 0))
    add(k, "proof", "upper reactant face pulled in", pull(T + ("next", 1), 1))
    add(k, "proof", "lower reactant face pulled in", pull(T + ("next", 2), 0))
    add(k, "proof", "enclosure too small", shrink_enclosure)
    add(k, "proof", "enclosure misses the start", pull(T + ("enclosure", 0), 0))
''')
r('''    proof(k, "neighbour temperature face pulled in", ("tube", 20, "next", 2, 1), shift("-1/50"))''',
  '''    add(k, "proof", "neighbour temperature face pulled in", pull(("tube", 20, "next", 2), 1))
    add(k, "proof", "hot cell lower face pulled in", pull(("tube", 20, "next", 0), 0))''')
r('''            first = {"statement": (BIND,), "proof": allowed, "raw": allowed}[case[2]]
''','''            # With pins active the digest may object before the rational parser does.
            first = {"statement": (BIND,), "proof": allowed, "raw": (SCHEMA, BIND)}[case[2]]
''')
r('allowed = case[4] if type(case[4]) is tuple else (case[4],)','allowed = (case[4],)')
open(p,'w').write(s)
