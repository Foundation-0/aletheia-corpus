import re
p='deliverable/coupled_oaro_zld_solver.py'
s=open(p).read()
# cache batch module states
s=s.replace("""        self.ph, self.j, self.y, self.na = ph, jset, ypass, na
        self.P = None
""","""        self.ph, self.j, self.y, self.na = ph, jset, ypass, na
        self.P = None
        self.cache = {}
""")
s=s.replace("""        ph = self.ph; js = self.j
        P0 =""","""        if mT in self.cache:
            return self.cache[mT]
        ph = self.ph; js = self.j
        P0 =""")
s=s.replace("""        return dict(Pin=Pin, PT=PT, jk=jk, js=jsalt, J=y[7], hyd=hyd, mix=mix,
                    loc=(y[9] / ph.A, y[4], y[5], 0.0, 0.0, y[6]), gperm=y[8], J2=y[9])
""","""        self.cache[mT] = out = dict(
            Pin=Pin, PT=PT, jk=jk, js=jsalt, J=y[7], hyd=hyd, mix=mix,
            loc=(y[9] / ph.A, y[4], y[5], 0.0, 0.0, y[6]), gperm=y[8])
        return out
""")
a=s.index("def batch_ro("); b=s.index("def mvr(")
new='''def batch_ro(ph, led, m_f, Lw, returns, m_feed, jset, hold, n, na, ypass=0.1, isohaline=True, down=0.05,
             name="batch RO"):
    """Tank balance marched backwards from the discharge composition m_f. Diluted sweep streams
    returns=[(w,s)] are injected when the tank molality equals their own (isohaline), otherwise, or if
    they are more dilute than the cycle-start blend, they are mixed with the feed at cycle start."""
    mod = BatchModule(ph, jset, ypass, na)
    ret = hold * Lw                                         # brine retained in the module between cycles
    KEYS = 12
    returns = [r for r in returns if r[0] > 0]
    pend = sorted(returns, key=lambda r: -r[1] / r[0])
    brk = [r[1] / r[0] for r in pend if m_feed < r[1] / r[0] < m_f] if isohaline else []
    pts = [m_f] + brk + [0.97 * m_feed]

    def rhs(m, W):
        s = mod.state(m)
        th = W / (m * s["jk"] - s["js"])
        return [s["jk"] * th, th, s["hyd"] * th, s["mix"] * th] + [x * th for x in s["loc"]] + \\
               [s["J"] * th, s["gperm"] * th]

    def step(m, Y, ds):
        k1 = rhs(m, Y[0]); k2 = rhs(m - ds / 2, Y[0] + ds / 2 * k1[0])
        k3 = rhs(m - ds / 2, Y[0] + ds / 2 * k2[0]); k4 = rhs(m - ds, Y[0] + ds * k3[0])
        return [a + ds / 6 * (p + 2 * q + 2 * r + t) for a, p, q, r, t in zip(Y, k1, k2, k3, k4)]

    def blend(m, W, E):                                     # zero when tank = feed + retained + pending returns
        return (m * W - ret * m_f - sum(e[1] for e in E)) - m_feed * (W - ret - sum(e[0] for e in E))

    def node(m, Y):
        s = mod.state(m)
        return [m, Y[0], Y[1], s["Pin"], s["PT"], s["J"], s["js"], s["jk"]]

    Y = [Lw + ret] + [0.0] * (KEYS - 1); m = m_f; recs = []; done = False
    for j in range(len(pts) - 1):
        nn = max(3, int(round(n * (pts[j] - pts[j + 1]) / (pts[0] - pts[-1]))))
        ds = (pts[j] - pts[j + 1]) / nn; rec = [node(m, Y)]
        for i in range(nn):
            Yn = step(m, Y, ds)
            if blend(m - ds, Yn[0], pend) <= 0:             # cycle start lies inside this step
                x0, f0, x1 = 0.0, blend(m, Y[0], pend), ds
                f1 = blend(m - ds, Yn[0], pend)
                for _ in range(60):
                    x2 = x1 - f1 * (x1 - x0) / (f1 - f0) if f1 != f0 else x1
                    x2 = min(max(x2, 0.0), ds)
                    Yn = step(m, Y, x2); f2 = blend(m - x2, Yn[0], pend)
                    x0, f0, x1, f1 = x1, f1, x2, f2
                    if abs(x1 - x0) < 1e-15 or abs(f1) < 1e-15 * Lw: break
                m, Y = m - x1, Yn; rec.append(node(m, Y)); done = True
                break
            m = pts[j] - (i + 1) * ds; Y = Yn; rec.append(node(m, Y))
        recs.append(rec)
        if done: break
        if pend:
            r = pend.pop(0); Y[0] -= r[0]
            led.streams.setdefault("isohaline_injections", []).append([m, r[0], r[1]])
    if not done: raise Infeasible("batch start not reached")
    tot = Y; Ws = Y[0]; ms = m
    F = (Ws - ret - sum(e[0] for e in pend), ms * Ws - ret * m_f - sum(e[1] for e in pend))
    led.loss["stream_mixing"] += (F[0] * gsol(F[1] / F[0]) + ret * gsol(m_f)
                                  + sum(e[0] * gsol(e[1] / e[0]) for e in pend) - Ws * gsol(ms) + tot[3])
    led.add_local(tot[4:10]); led.JA += tot[10]; led.area += tot[1]; led.perm_g += tot[11]
    led.down_area = tot[1] * down / (1 - down)              # idle membrane during valve switching
    led.perm_w += F[0] + sum(r[0] for r in returns) - Lw
    led.perm_s += F[1] + sum(r[1] for r in returns) - m_f * Lw
    led.hyd += tot[2]; led.hyd_items.append([name, "batch", tot[2], 1.0])
    for r in recs:
        led.modules.append(dict(name=name, kind="batch", Dw=0.0, Ds=0.0, area0=0.0, rec=r))
        led.Pmaxseen = max(led.Pmaxseen, max(x[3] for x in r))
    return F


'''
s=s[:a]+new+s[b:]
s=s.replace('F = batch_ro(ph, led, d["m_ro"], Lw, (0.0, 0.0), M_FEED','F = batch_ro(ph, led, d["m_ro"], Lw, [], M_FEED')
# section: taps may add (draw, w>0) or remove (return, w<0)
s=s.replace('''            if j < len(taps):
                w, mt = taps[j]
                Lk += w; Dw += w; Ds += w * mt
                draws.append((w, mt, Ph))''','''            if j < len(taps):                                # w>0: sweep drawn here; w<0: return injected here
                w, mt = taps[j]
                Lk += w; Dw += w; Ds += w * mt
                draws.append((w, mt, Ph))''')
a=s.index("def arch_hybrid("); b=s.index("ARCH = dict(")
new='''def arch_hybrid(ph, d, n=60, na=6, **k):
    """Batch RO + one counterflow column whose sweep inventory is tapered in both directions.
    d: m_top (column brine composition; MVR finishes to 250 g/L if lower), m_bot = last section m_lo
    (batch discharge = column inlet), sections from the brine end down, each
      {m_lo, P, sweeps:[[kg/kg brine water, m_tap],...], bleed}
    sweeps are drawn from the pressurised channel at the point where its composition is m_tap; 'bleed'
    is the fraction of the sweep leaving the section that is taken out and put back into the
    pressurised channel (or the batch tank) at the point/time where that has the same composition."""
    led = Ledger(); m_top = d["m_top"]
    if m_top < M_BRINE - 1e-12:
        Lw = M_BRINE / m_top
        D = mvr(ph, led, Lw, m_top, M_BRINE)
    else:
        Lw = 1.0; D = 0.0
    B = (Lw - D, Lw * m_top)
    V = (0.0, 0.0); L = Lw; mh = m_top; Pnext = None; rets = []
    nsec = len(d["sections"])
    for i, sec in enumerate(d["sections"]):
        P = sec["P"] * 1e5; mlo = sec["m_lo"]
        if not mlo < mh - 1e-3: raise Infeasible("section order")
        add_w = add_s = 0.0; sw = []; topdraw = 0.0; gin = 0.0
        for w, mt in sec["sweeps"]:
            w = w * Lw
            if w <= 0: continue
            if mt >= mh - 1e-9: mt = mh; topdraw += w       # draw from the section's own retentate
            elif mt <= mlo: raise Infeasible("tap outside section")
            else: sw.append((w, mt))
            add_w += w; add_s += w * mt; gin += w * gsol(mt)
        Vin = (V[0] + add_w, V[1] + add_s)
        if Vin[0] <= 0: raise Infeasible("no sweep")
        if V[0] > 0 and add_w > 0:                         # sweep blending
            led.loss["stream_mixing"] += V[0] * gsol(V[1] / V[0]) + gin - Vin[0] * gsol(Vin[1] / Vin[0])
        elif add_w > 0:
            led.loss["stream_mixing"] += gin - Vin[0] * gsol(Vin[1] / Vin[0])
        Ltop = L; L = L + topdraw
        here = [r for r in rets if mlo < r[1] / r[0] < mh]
        rets = [r for r in rets if r not in here]
        taps = sw + [(-r[0], r[1] / r[0]) for r in here]
        Lin, Vout, draws, Pout, Psin = oaro_section(ph, led, f"column section {i + 1}", mh, mlo, L, Vin,
                                                    taps, P, n)
        if V[0] > 0: led.pump(vol(*V), Psin, "sweep booster")
        if topdraw > 0: led.erd(vol(topdraw, topdraw * mh), Pout - Psin, f"section {i + 1} top draw", ph)
        for w, mt, Pd in draws:
            if w > 0: led.erd(vol(w, w * mt), Pd - Psin, f"section {i + 1} side draw", ph)
            else: led.pump(vol(-w, -w * mt), Pd, f"section {i + 1} matched return")
        if i == 0: led.erd(vol(Lw, Lw * m_top), Pout, "column brine let-down", ph)
        elif Pnext >= Pout: led.pump(vol(Ltop, Ltop * mh), Pnext - Pout, "section booster")
        else: led.erd(vol(Ltop, Ltop * mh), Pout - Pnext, "section let-down", ph)
        bl = sec.get("bleed", 0.0)
        if i < nsec - 1 and bl > 0:
            r = (bl * Vout[0], bl * Vout[1]); rets.append(r)
            Vout = (Vout[0] - r[0], Vout[1] - r[1])
        V, L, mh, Pnext = Vout, Lin, mlo, P
    led.pump(vol(L, L * mh), Pnext, "column feed")
    rets = rets + [V]
    if any(r[1] / r[0] >= mh for r in rets): raise Infeasible("return more concentrated than column feed")
    if d.get("front", "batch") == "batch":
        F = batch_ro(ph, led, mh, L, rets, M_FEED, d["j"] * LMH, d["hold"], n, na,
                     isohaline=d.get("isohaline", True))
    else:
        R1 = (sum(r[0] for r in rets), sum(r[1] for r in rets))
        led.loss["stream_mixing"] += sum(r[0] * gsol(r[1] / r[0]) for r in rets) - R1[0] * gsol(R1[1] / R1[0])
        F, Pout = ro_continuous(ph, led, mh, L, d["P_ro"] * 1e5, R1, M_FEED, n)
        led.erd(vol(L, L * mh), Pout, "RO brine", ph)
    return finish(ph, led, F, B, "Batch RO + tapered column" + (" + MVR" if D else ""))


'''
s=s[:a]+new+s[b:]
open(p,'w').write(s)
t=open('work/t1.py').read()
t=t.replace("sections=[dict(m_lo=3.0,P=75.0,sweeps=[[0.4,4.2]]),dict(m_lo=1.25,P=75.0,sweeps=[])]","sections=[dict(m_lo=3.0,P=75.0,sweeps=[[0.8,4.4]]),dict(m_lo=2.0,P=75.0,sweeps=[],bleed=0.4),dict(m_lo=1.25,P=75.0,sweeps=[])]")
open('work/t1.py','w').write(t)
