import os
p=os.environ['S']+'/verify_async_vlsi_interconnect.py';s=open(p).read()
def R(a,b,n=1):
    global s
    if s.count(a)!=n: raise SystemExit("count %d for: %s"%(s.count(a),a[:90]))
    s=s.replace(a,b)
R('''        CODES.append(dict(nm=nm, a=al, b=2 * al, k=mask_class(ms), W=n + 1, T=T, kind=kind, det=det(ms, wires)))
''','''        ka = min(mask_class([m << 1 | 1 for m in ms]), mask_class([m | 1 << n for m in ms]))       # strobe on either edge wire
        CODES.append(dict(nm=nm, a=al, b=2 * al, k=mask_class(ms), ka=ka, W=n + 1, T=T, kind=kind, det=det(ms, wires)))
''')
R('''    mc("LWC 2x(0-or-1-of-15) shielded"''','''    mc("LWC-13 (lightest 256)", lightest(range(8192), 256), 13, "free")
    mc("LWC 2x(0-or-1-of-15) shielded"''')
R('''b=b, k=k, W=n + 1, T=1, kind="free", det=det(cb, range(n))))
''','''b=b, k=k, ka=edge_class(cb, n, k), W=n + 1, T=1, kind="free", det=det(cb, range(n))))
''')
R('b=F(2 * al), k=2, W=2, T=T, kind="free", det=dt))','b=F(2 * al), k=2, ka=3, W=2, T=T, kind="free", det=dt))')
R('''CODES = []
def build():
''','''def edge_class(cb, n, k):
    """class of a state-dependent codebook once a strobe toggles next to its lowest or highest wire (worst strobe direction)"""
    def end(pick):
        best = k
        for u in {pick(w) for w in cb}:
            for v in {pick(w) for w in cb}:
                d0, d1 = (v & 1) - (u & 1), (v >> 1) - (u >> 1)
                if d0: best = max(best, 3, 2 + (1 if not d1 else 0 if d1 == d0 else 2))
        return best
    return min(end(lambda w: w & 3), end(lambda w: w >> (n - 1) & 1 | w >> (n - 3) & 2))

def strobed_state_dep(n, pos, maxw, kmax, kap):
    """Upper bound on the mean word energy of this one-strobe code: from every bus state u take the 256 next states
    with the least cost(u,v) + h(v) - h(u), where h = kap*L*(number of neighbouring wires at different levels)/16.
    The potential telescopes, so the mean energy is at most the worst per-state average. n wires including a strobe
    at `pos`, which toggles every word; pos=None means the strobe is behind its own shield."""
    full = (1 << n) - 1; sb = 0 if pos is None else 1 << pos; worst = dict.fromkeys(LAMS, 0)
    walls = [pc((x ^ x >> 1) & full >> 1) for x in range(1 << n)]
    masks = [m for m in range(1 << n) if m & sb == sb and pc(m & ~sb) <= maxw]
    for u in range(1 << n):
        if u & sb or pos is None and u >> n - 1: continue          # the other half follows by complementing every wire
        h = {}
        for m in masks:
            P, N = m & ~u, m & u; same = P & P >> 1 | N & N >> 1; opp = P & N >> 1 | N & P >> 1
            if kmax == 2 and (opp & ~(same << 1) | opp << 1 & ~same) & full: continue      # Miller factor above 1+2L
            w = pc(m); key = w, 2 * w - 2 * pc(same) + 2 * pc(opp), walls[u ^ m] - walls[u]; h[key] = h.get(key, 0) + 1
        for l in LAMS:
            left = 256; t = 0
            for c, k in sorted((16 * (a + l * b) + kap * l * d, k) for (a, b, d), k in h.items()):
                k = min(k, left); t += k * c; left -= k
            if left: raise RuntimeError("fewer than 256 next states")
            worst[l] = max(worst[l], t)
    return {l: F(worst[l], 4096) + (1 + 2 * l if pos is None else 0) for l in LAMS}

def strobed_floor(n, l):
    """Lower bound for EVERY one-strobe code with 256 next words per bus state on n wires (idle wires and shields included):
    a transition of weight w in r runs costs at least w + 2*L*r, and one of the wires is the strobe."""
    best = None
    for pos in range(n):
        st = {(0, 0): 1}
        for i in range(n):
            nx = {}
            for (c, on), k in st.items():
                for b in ((1,) if i == pos else (0, 1)):
                    key = c + (1 + (0 if on else 2 * l) if b else 0), b; nx[key] = nx.get(key, 0) + k
            st = nx
        left = 256; t = 0
        for (c, _), k in sorted(st.items()):
            k = min(k, left); t += k * c; left -= k
        best = min(best or F(t, 256), F(t, 256))
    return best

CODES = []
def build():
''')
R('''    fronts = {}
    for acc in''','''    sd = (("strobed state-dep 10+1 wires", strobed_state_dep(11, 5, 10, 4, 8), 12, 4), ("strobed state-dep 12 wires", strobed_state_dep(12, None, 4, 2, 4), 15, 2))
    for nm, e, W, k in sd: print("      %-28s W=%d (strobe included), D<=1+%dL, E_word at most: %s" % (nm, W, k, "  ".join("L=%d:%s" % (l, e[l]) for l in LAMS)))
    fronts = {}
    for acc in''')
R('k=ca[l][2], W=10, T=1,','k=ca[l][2], ka=4, W=10, T=1,')
R('''                    if k >= 3 and c["nm"] != "LWC 4x(2b/3w)": opts.append((a + t, b + 2 * t, W + 1, 4))   # adjacent strobe
''','''                    opts.append((a + t, b + 2 * t, W + 1, c["ka"]))   # strobe right next to an edge wire, exact class, no code left out
''')
R('''            fr = [p for p in pts if not any''','''            if acc[0] != "A": pts += [(nm, "free", (e[l] / 8, 1 + k * l, -F(8, W))) for nm, e, W, k in sd]
            fr = [p for p in pts if not any''')
R('''    check("EXACT", "F2 frontier B (strobe charged) contains DI codes at every L", all(set(B_di[l]) == {"2ph 1-of-16 x2 shielded", "2ph 4-of-11", "2ph sparse-14"} for l in LAMS))
''','''    one, four = "2ph 1-of-16 x2 shielded", "2ph 4-of-11"
    check("EXACT", "F2 frontier B (strobe charged): the only DI codes left are 1-of-16 x2 at every L and 4-of-11 at L=0", B_di == {l: [one] + [four] * (l == 0) for l in LAMS})
''')
R('''    r2 = by["2ph S2x8 x2 shielded (RTL)"]; q4''','''    for nm, e, W, k in sd:
        di = by[four if W == 12 else "2ph sparse-14"]
        check("EXACT", "F7 %s beats %s at L=1,2,4,5 on the same tracks with no worse D" % (nm, di["nm"]), di["W"] == W and k <= di["k"] and all(e[l] < di["a"] + di["b"] * l for l in LAMS if l),
              "; ".join("L=%d: %s < %s" % (l, e[l], di["a"] + di["b"] * l) for l in LAMS if l))
    l13 = by["LWC-13 (lightest 256)"]
    check("EXACT", "F7a at L=0 (no coupling, every D is 1) sparse-14 also loses, to strobed LWC-13 on the same 15 tracks", l13["W"] + 1 == 15 and l13["a"] + 1 < sp14["a"], "%s < %s" % (l13["a"] + 1, sp14["a"]))
    fl = strobed_floor(11, 0); check("EXACT", "F8 at L=0 no one-strobe code on 12 tracks reaches the energy of 4-of-11", fl > 4, "%s > 4" % fl)
    fl = {l: strobed_floor(33, l) for l in (0, 1, 2, 3, 4, 5)}
    check("EXACT", "F9 1-of-16 x2 (energy 2+4L, 34 tracks) beats EVERY one-strobe code on 34 tracks, state-dependent or not, for L=0,1,2,3,4; at L=5 the bound no longer decides",
          all((fl[l] > 2 + 4 * l) == (l < 5) for l in fl), "; ".join("L=%d: floor %s vs %d" % (l, fl[l], 2 + 4 * l) for l in fl))
    c, f = by["sparse LWC-12"], by["CAC FPF-11"]
    check("EXACT", "F10 sparse LWC-12 with the strobe on its edge strictly dominates FPF-11 with a shielded strobe, for every L>=0", (c["ka"], f["k"]) == (3, 3) and c["W"] + 1 == f["W"] + 2 and c["a"] < f["a"] and c["b"] < f["b"],
          "W=%d, D=1+3L, %s+%sL < %s+%sL" % (c["W"] + 1, c["a"] + 1, c["b"] + 2, f["a"] + 1, f["b"] + 2))
    check("EXACT", "F10a so FPF-11 is on frontier B at no L, with the strobe shielded or on its edge (class 1+%dL)" % f["ka"], not any(p[0] == "CAC FPF-11" for l in LAMS for p in fronts["B", l]))
    t14 = [m for m in range(1 << 14) if pc(m) == 3 and not m & m >> 1 & m >> 2]
    check("EXACT", "F11 LIMIT of the list: 3-of-14 without three in a row is a DI byte code (alpha 3, 15 tracks, D<=1+3L) not in the table; at L=0 no one-strobe code on 15 tracks reaches it",
          len(t14) >= 256 and mask_class(t14) == 3 and strobed_floor(14, 0) > 3, "%d words, floor %s" % (len(t14), strobed_floor(14, 0)))
    r2 = by["2ph S2x8 x2 shielded (RTL)"]; q4''')
open(p,'w').write(s)
