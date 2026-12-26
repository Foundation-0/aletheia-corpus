s=open('bridge5_fibre_pricing.py').read()
s=s.replace("""node_cap=None, stop_at=None):
""","""node_cap=None, stop_at=None, record=None):
""").replace("""        symmetry). All weights must be constant on the point orbits (checked).\"\"\"
""","""        symmetry). All weights must be constant on the point orbits (checked).
        record: a list that receives the search tree (symmetry off), see certificate().\"\"\"
""")
s=s.replace("""        stack = [(top, 0, {}, self.sp)]; self.leaves = []
        while stack:
            I, exc, flow, H = stack.pop()
""","""        stack = [(top, 0, {}, self.sp if record is None else self.sp[:1], None)]
        while stack:
            I, exc, flow, H, slot = stack.pop()
            if record is not None:
                here = []; (record if slot is None else slot).append(here); exc0 = exc
""")
s=s.replace("""            if (lb > 0) if collect else (lb >= best[0]): continue
            if collect and not free:
""","""            if (lb > 0) if collect else (lb >= best[0]):
                if record is not None:
                    fl = [(A, B, q) for B in nf for A, q in nf[B].items()]
                    fl += [(A, (C.orw(K, A) & exc0).bit_length() - 1, -val[A]) for A in mem(dead & neg)]
                    here += ["leaf", fl]
                continue
            if collect and not free:
                if record is not None: here += ["fibre", I]
""")
s=s.replace("""            stack.append((I, exc | orb, nf, H))
            if not J & exc: stack.append((J, exc, nf, Hs))
""","""            assert not J & exc
            ex = exc | orb if record is None else exc0 | orb
            if record is not None: here += ["split", pick, a := [], b := []]
            stack.append((I, ex, nf, H, record and b))
            stack.append((J, exc if record is None else exc0, nf, Hs, record and a))
""")
s=s.replace("""record and b))""","""b if record is not None else None))""").replace("""record and a))""","""a if record is not None else None))""")
s=s.replace("""    def tight_face(self, w, v):""","""    def certificate(self, w, v, collect=False):
        \"\"\"Proof tree that every fibre has value >= 0. Nested tuples:
          (0, [(P, B, q), ...])  leaf: implications P -> B = P|g with multipliers q >= 0
          (1, A, t_in, t_out)    split on A in G / A not in G
          (2, G)                 (collect only) the node contains no fibre but G
        Without symmetry reduction, so a checker needs nothing but the definition of a fibre.\"\"\"
        rec = []
        r = self.solve(w, v, collect=collect, record=rec)
        assert r[1] is None and r[0] == 0
        def conv(x):
            if x[0] == "leaf": return (0, x[1])
            if x[0] == "fibre": return (2, x[1])
            return (1, x[1], conv(x[2][0]), conv(x[3][0]))
        sys.setrecursionlimit(10000)
        return conv(rec[0])

    def tight_face(self, w, v):""")
open('bridge5_fibre_pricing.py','w').write(s)
