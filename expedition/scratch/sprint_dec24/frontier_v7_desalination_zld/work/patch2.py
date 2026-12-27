p='../deliverable/coupled_oaro_zld_solver.py'
s=open(p).read()
def rep(a,b,c=1):
    global s
    assert s.count(a)==c,(s.count(a),a); s=s.replace(a,b)
rep("""    hi = A * drive * 1.05 + 1e-12
""","""    # RO: the local permeate is itself salty, so the flux can exceed A*(dP - pi_f); bracket with A*dP
    hi = A * (dP if cs is None else drive * 1.05) + 1e-12
""")
rep("x0 = J0 if (J0 is not None and lo < J0 < hi) else 0.2 * hi","x0 = J0 if (J0 is not None and lo < J0 < hi) else min(0.2 * hi, A * drive)")
# graded marching grid: m = m_hi - span*t^2
rep("""    ds = (m_hi - m_lo) / n
    y = [Lw, 0.0, Ph, Ps]""","""    span = m_hi - m_lo; h = 1.0 / n
    y = [Lw, 0.0, Ph, Ps]""")
a=s.index("    m = m_hi\n    for i in range(n):\n        k1, e = rhs(m, y)"); b=s.index("def oaro_section(")
s=s[:a]+'''    def f(t, y):                                            # graded: m = m_hi - span*t^2 resolves the pinch
        d, e = rhs(m_hi - span * t * t, y)
        w = 2 * span * t
        return [w * x for x in d], e

    for i in range(n):
        t = i * h
        k1, e = f(t, y)
        if rec is not None:
            rec.append([m_hi - span * t * t, y[0], y[1], y[2], y[3], e[0], e[1]])
        k2, _ = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3, _ = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4, _ = f((i + 1) * h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(y, k1, k2, k3, k4)]
    if rec is not None:
        _, e = rhs(m_lo, y)
        rec.append([m_lo, y[0], y[1], y[2], y[3], e[0], e[1]])
    return y


'''+s[b:]
# batch: breakpoint where the pressure cap releases, graded there as well
rep("""    pts = [m_f] + brk + [0.97 * min([m_feed] + [r[1] / r[0] for r in pend])]
""","""    pts = [m_f] + brk + [0.97 * min([m_feed] + [r[1] / r[0] for r in pend])]
    a, b = 0.5 * m_feed, m_f                                # composition at which the pressure cap binds
    capped = lambda m: mod.axial(m, ph.Pmax, jset)[1][7] - jset
    if capped(b) < 0:
        fa, fb = capped(a), capped(b)
        for _ in range(60):
            c = 0.5 * (a + b); fc = capped(c)
            if fc > 0: a = c
            else: b = c
            if b - a < 1e-13: break
        if all(abs(b - x) > 1e-6 for x in pts): pts = sorted(pts + [b], reverse=True)
        mod.kink = b
""")
rep("""        if y[7] <= js:
            Pin = ph.Pmax
""","""        if mT >= self.kink - 1e-12:
            Pin = ph.Pmax
""")
rep("""        self.P = None
        self.cache = {}
""","""        self.P = None
        self.kink = 1e9                                     # tank molality above which the cap binds
        self.cache = {}
""")
rep("""        nn = max(3, int(round(n * (pts[j] - pts[j + 1]) / (pts[0] - pts[-1]))))
        ds = (pts[j] - pts[j + 1]) / nn; rec = [node(m, Y)]
        for i in range(nn):
            Yn = step(m, Y, ds)
""","""        nn = max(4, int(round(n * (pts[j] - pts[j + 1]) / (pts[0] - pts[-1])))); rec = [node(m, Y)]
        sp = pts[j] - pts[j + 1]; first = j == 0 and nn >= 4
        if first: nn = max(nn, n // 2)
        g = (lambda i: sp * (i / nn) ** 2) if first else (lambda i: sp * i / nn)
        for i in range(nn):
            ds = g(i + 1) - g(i)
            Yn = step(m, Y, ds)
""")
rep("            m = pts[j] - (i + 1) * ds; Y = Yn; rec.append(node(m, Y))","            m = pts[j] - g(i + 1); Y = Yn; rec.append(node(m, Y))")
rep("""        if pend:
            r = pend.pop(0); Y[0] -= r[0]""","""        if pend and isohaline and abs(m - pend[0][1] / pend[0][0]) < 1e-12:
            r = pend.pop(0); Y[0] -= r[0]""")
open(p,'w').write(s)
c=open('k.c').read()
def r2(a,b):
    global c
    assert c.count(a)==1,a; c=c.replace(a,b)
r2("double hi=p->A*dr*1.05+1e-12,lo=1e-13,x0=(J0>lo&&J0<hi)?J0:0.2*hi","double hi=p->A*(ro?dP:dr*1.05)+1e-12,lo=1e-13,x0=(J0>lo&&J0<hi)?J0:fmin(0.2*hi,p->A*dr)")
a=c.index(" double ds=(mh-ml)/n,J0=-1,k[4][12]"); b=c.index("static int rhsa(")
c=c[:a]+''' double sp=mh-ml,h=1.0/n,J0=-1,k[4][12],t[12];for(int i=0;i<12;i++)y[i]=0;y[0]=L;y[2]=Ph;y[3]=Ps;
#define F(T,Y,D) {double T_=(T);if((e=rhsm(p,mh-sp*T_*T_,Y,Dw,Ds,ro,&J0,D)))return e;for(int j=0;j<12;j++)(D)[j]*=2*sp*T_;}
 for(int i=0;i<n;i++){int e;double x=i*h;
  F(x,y,k[0]); for(int j=0;j<12;j++)t[j]=y[j]+h/2*k[0][j];
  F(x+h/2,t,k[1]); for(int j=0;j<12;j++)t[j]=y[j]+h/2*k[1][j];
  F(x+h/2,t,k[2]); for(int j=0;j<12;j++)t[j]=y[j]+h*k[2][j];
  F((i+1)*h,t,k[3]); for(int j=0;j<12;j++)y[j]+=h/6*(k[0][j]+2*k[1][j]+2*k[2][j]+k[3][j]);}
 return 0;}
'''+c[b:]
open('k.c','w').write(c)
v=open('../deliverable/independent_thermo_verifier.py').read()
def r3(a,b,n=1):
    global v
    assert v.count(a)==n,(v.count(a),a); v=v.replace(a,b)
r3("(dP - osm(mf) + (0 if ms is None else osm(ms))) * 1.01 + 1e-11","(dP if ms is None else (dP - osm(mf) + osm(ms)) * 1.01) + 1e-11")
# quadrature in the graded coordinate t = sqrt((m0-m)/(m0-m_end))
r3("""        x = -m
        if md["kind"] in ("oaro", "ro"):""","""        x = np.sqrt(np.maximum(0, (m[0] - m) / (m[0] - m[-1]))); jac = 2 * x * (m[0] - m[-1])   # dm = -jac dx
        if md["kind"] in ("oaro", "ro"):""")
r3("dA = L / (m * J / NU - Js)\n","dA = L / (m * J / NU - Js) * jac\n")
r3("dth = L / (m * jk - js); S = m * L","dth = L / (m * jk - js) * jac; S = m * L")
open('../deliverable/independent_thermo_verifier.py','w').write(v)
