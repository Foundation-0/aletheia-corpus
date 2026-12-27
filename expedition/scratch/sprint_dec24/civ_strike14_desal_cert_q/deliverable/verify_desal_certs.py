#!/usr/bin/env python3
"""Check rational witnesses directly. No numerical solver or generator dependency."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import hashlib
import json
from math import isqrt
from pathlib import Path
import re
import sys


class Invalid(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Invalid(reason)


def fields(obj, keys, reason="fields"):
    need(type(obj) is dict and obj.keys() == set(keys.split()), reason)


def vector(a, n, reason="length"):
    need(type(a) is list and len(a) == n, reason)
    return a


def rat(x):
    need(type(x) is str and len(x) <= 100 and re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", x), "rational")
    r = Q(x)
    need(str(r) == x, "canonical rational")
    return r


G = 2**24
F, R, B = Q(10), Q(9, 20), Q(11, 200)
K, Z = Q(7, 2000), Q(24, 25)
EP, EB, DRAIN = Q(22, 25), Q(17, 20), Q(1, 100)
ZERO = (Q(0),)*8
U = ((Q(21,20),)*8, ZERO)
ST = ((Q(1),)*2 + (Q(9,5),)*6, ZERO)
BOOST = (Q(0),)*4 + (Q(2),) + (Q(0),)*3
ISD = ST[0], BOOST
ALT = (Q(3,2),)+(Q(9,5),)*7, BOOST
MID = Q(38), Q(25), Q(1,25)
COLD = Q(399,10), Q(22), Q(3,50)
HOT = COLD[0], Q(28), COLD[2]
DOMAIN = ((Q(361,10), COLD[0]), (COLD[1], HOT[1]), (Q(1,50), COLD[2]))
CONTRACT = dict(N=8, grid=G, area="40", feed_flow="10", k_ref="160", q_ref="8",
                k_temp="3/100", kappa=str(K), osmotic="37/50", B_over_A=str(B),
                E_below_25C="3020", E_above_25C="2640", T_zero_K="5463/20",
                T_ref_K="5963/20", c_scale_40C="82", J_max="28", ndp_min="1",
                dp_max="1", permeate_tds_max="1/2", eta_pump=str(EP), eta_booster=str(EB),
                eta_interstage=str(EB), eta_intake=str(EB), eta_px=str(Z),
                px_lubrication=str(DRAIN), p_intake="2", p_lp_out="1",
                loss_box_max="3", comparison_min_flow="4")
PINS = {
    "cert1_average_flux_blindness": "315f2f55175c4a13020adc8a098193c0edf5fcc0362c1a5cc3c7cc2e257805ca",
    "cert2_disturbance_cliff": "a91b8b31b8af1405620ff9607d7dd634a1f8a246dda15c5cde031d694e8c08f9",
    "cert3_staged_energy": "8e67503e5e3176b8a1945ccef660aa165aafea1411d30f2492e68e56a936b8e6",
    "cert4_energy_floor": "4fd17648ff68ea3ffd275c42eba070f77ded0fb1b3da8b6633f4151e59cc71a7",
}


def val(x):
    need(type(x) is int and 0 <= x <= 1000*G, "grid")
    return Q(x, G)


def row(a, n=8):
    return list(map(val, vector(a, n)))


def pair(a):
    lo, hi = row(a, 2)
    need(lo <= hi, "order")
    return lo, hi


def ends(x, unit=G):
    n = x.numerator * unit
    d = x.denominator
    return Q(n//d, unit), Q(-(-n//d), unit)


def exponential(x, upper):
    """Degree 25 in Horner form. Twice term 25 covers it and the entire tail."""
    if x < 0:
        return 1/exponential(-x, not upper)
    need(x <= Q(3,2), "Taylor domain")
    unit = 2**82
    n, d = x.numerator*unit, x.denominator
    w = (n+d-1 if upper else n)//d
    t = unit*(2 if upper else 1)
    for i in range(25, 0, -1):
        h = unit*i
        t = unit+(t*w+(h-1 if upper else 0))//h
    return Q(t, unit)


@lru_cache(maxsize=32768)
def flow_factor(u, upper):
    """Bound the power directly by comparing eighth powers with (u/8)^7."""
    need(4 <= u <= F, "mean flow")
    d = 2**54
    z = (u.numerator**7 * d**8)//((8*u.denominator)**7)
    # Integer square root commutes with rounding down on nonnegative inputs.
    l = isqrt(isqrt(isqrt(z)))
    h = l+1
    need(l**8 <= z < h**8, "eighth power")
    return Q(h if upper else l, d)


def factor(t, upper):
    kelvin = t+Q(5463,20)
    return exponential((3020 if t < 25 else 2640)*(t-25)/(kelvin*Q(5963,20)), upper)


def alpha(t):
    return Q(37,50)*(20*t+5463)/5963


def film(t):
    return 40+Q(24,5)*t


def limit(t):
    return Q(41,5000)*(140-t)*(t+60)


def beta(j, u, k, upper):
    return exponential(j/(k*flow_factor(u, not upper)), upper)


def domain_checks():
    # Constants used in the derivative signs and Brouwer box in PROOF.md.
    need(25/Q(11,5) > K*5 and K*10**3 < Q(7,10)*300, "derivatives")
    need(100*(1-Q(7,8)*Q(3,7))/(190*flow_factor(Q(4), True)) > Q(1,2), "inlet sign")
    need(0 < DRAIN < 1-Z and 0 < Z < 1 and EP > EB > 0, "pump sign")
    # At the least possible discharge head the high side still loses pressure.
    need((1-DRAIN-Z)*(40-8*K*F**2) > 2*Z*(1-DRAIN)-1, "exchange sign")
    need(beta(Q(120), Q(26,5), film(Q(19)), True)*Q(460)*B*Q(11,5)/(25*Q(26,5)) < 3,
         "global loss bound")


class Range:
    def __init__(self, box, design, recovery):
        (s, t, e) = box
        need(36 <= s[0] <= s[1] <= 42 and 19 <= t[0] <= t[1] <= 31 and
             0 <= e[0] <= e[1] <= Q(4,25), "input domain")
        self.out = F*(1-recovery)
        self.stage = design[1]
        self.sal, self.mix = s, [x*(1-DRAIN) for x in e]
        self.pi = alpha(t[0]), alpha(t[1])
        self.k = film(t[0]), film(t[1])
        f = factor(t[0], False), factor(t[1], True)
        self.a = [[ends(a*f[i], 2**40)[i] for a in design[0]] for i in (0,1)]
        need(Q(26,5) <= self.out <= Q(11,2) and self.k[1] <= 190 and
             self.pi[0] >= Q(7,10) and max(self.a[1]) < Q(11,5) and min(self.a[0]) > 0,
             "comparison constants")

    def salt(self, losses):
        result = []
        for i in (0,1):
            l = [a[1-i] for a in losses]
            s, e = self.sal[i], self.mix[i]
            net = s*(F-self.out)-sum(l)
            need(net > 0, "mixing sign")
            initial = F*s+net*e/(1-e)
            need(initial <= 460 and initial-sum(l) >= 300, "salt domain")
            result.append([initial-sum(l[:j]) for j in range(8)])
        return result


def compare(q, r, p, a, pi, salt, k, lower, tag):
    """Test a proposed outlet bound by substitution into the pressure equation."""
    need(4 < r <= q <= F, tag+" flow")
    if not lower and r == q:
        return
    j, u = 25*(q-r), (q+r)/2
    required = K*u*u/2+j/a+pi*salt*beta(j,u,k,not lower)/u
    need(required >= p if lower else required <= p, tag+" residual")


def traverse(c, salt, start, path, lower, tag):
    i = 1 if lower else 0
    heads = []
    q = F
    for n, r in enumerate(path):
        start += c.stage[n]
        heads.append(start)
        compare(q,r,start,c.a[i][n],c.pi[1-i],salt[1-i][n],c.k[i],lower,tag)
        start -= K*(q+r)**2/4
        q = r
    return heads


def work(c, p, path):
    b = c.out
    x = b*(1-DRAIN)
    h = sum(c.stage)
    loss = K*sum((l+r)**2 for l,r in zip(path, path[1:]))/4
    pout = p+h-loss
    px = (Z*(b*pout+2*x)-b)/x
    need(2 < p and 2 <= px <= pout, "PX head")
    draw = 2*F/EB + (F-x)*(p-2)/EP + sum(q*y for q,y in zip(path,c.stage))/EB
    return tuple((draw+x*d/EB)/(36*(F-b)) for d in (max(0,p-px),p-px))


LAYER = "P qa qb qc qd J beta cw ndp loss dp"


def layer(c, obj, old):
    mass = c.salt(old)
    low, high = pair(obj["P"])
    need(low > 40, "PX pressure range")
    qa, qb = row(obj["qa"]), row(obj["qb"])
    need(qa[-1] > c.out > qb[-1], "shoot bracket")
    traverse(c,mass,low,qa,True,"qa")
    traverse(c,mass,high,qb,False,"qb")
    a, b = row(obj["qc"],7), row(obj["qd"],7)
    top = traverse(c,mass,high,a,True,"qc")
    bottom = traverse(c,mass,low,b,False,"qd")
    top.append(top[-1]-K*(a[-1]+a[-2])**2/4+c.stage[-1])
    bottom.append(bottom[-1]-K*(b[-1]+b[-2])**2/4+c.stage[-1])
    left, right = [F]+a+[c.out], [F]+b+[c.out]
    need(all(x <= y for x,y in zip(left,right)), "path order")
    data = {}
    for key in ("J","beta","cw","ndp","loss"):
        x, y = vector(obj[key],2)
        data[key] = list(zip(row(x), row(y)))
        need(all(l <= h for l,h in data[key]), key+" order")
    drops = row(obj["dp"])
    result = []
    for i in range(8):
        l, h = data["J"][i]
        ui = (left[i]+left[i+1])/2
        vi = (right[i]+right[i+1])/2
        amin, amax = c.a[0][i], c.a[1][i]
        ml, mh = mass[0][i], mass[1][i]
        if l > 25*(left[i]-right[i+1]) and l:
            compare(left[i],left[i]-l/25,bottom[i],amin,c.pi[1],mh,c.k[0],False,"low J")
        if h < 25*(right[i]-left[i+1]):
            compare(right[i],right[i]-h/25,top[i],amax,c.pi[0],ml,c.k[1],True,"high J")
        bl, bh = data["beta"][i]
        need(1 <= bl <= beta(l,vi,c.k[1],False) and bh >= beta(h,ui,c.k[0],True), "polarization")
        wl, wh = data["cw"][i]
        need(0 < wl <= bl*ml/vi and wh >= bh*mh/ui, "wall")
        nl, nh = data["ndp"][i]
        need(nl*amax <= l and nh*amin >= h, "driving pressure")
        need(drops[i] >= K*vi**2, "spacer")
        sl, sh = data["loss"][i]
        need(25*sl*(1+l/(amin*B)) <= l*wl and 25*sh*(1+h/(amax*B)) >= h*wh, "salt passage")
        result.append((max(sl,old[i][0]), min(sh,old[i][1])))
        need(result[-1][0] <= result[-1][1], "loss intersection")
    return result, (low,left), (high,right)


def verify_cell(obj, box, design, rec, verdict, uncapped=None):
    fields(obj,LAYER+" prior sec cp"+(" violation" if verdict=="unsafe" else ""), "cell schema")
    c = Range(box,design,rec)
    losses = [(Q(0),Q(3))]*8
    need(type(obj["prior"]) is list and 1 <= len(obj["prior"]) <= 6, "layers")
    for proof in obj["prior"]:
        fields(proof,LAYER,"layer schema")
        losses, _, _ = layer(c,proof,losses)
    losses, low, high = layer(c,obj,losses)
    need(min(obj["J"][0]) > 0, "positive flux")
    cp = val(obj["cp"])
    need(cp*(F-c.out) >= sum(b for a,b in losses), "product")
    x,y = work(c,*low), work(c,*high)
    lo,hi = pair(obj["sec"])
    need(0 < lo <= x[0] <= y[0] <= hi, "energy")
    if uncapped is not None:
        l,h = pair(uncapped)
        need(l <= x[1] <= y[1] <= h < lo, "throttling")
    tlo,thi = box[1]
    violations = []
    for i in range(8):
        if obj["J"][0][i] > 28*G:
            violations.append(["flux",i+1])
        if obj["cw"][0][i] > limit(thi)*G:
            violations.append(["scaling",i+1])
        if obj["ndp"][1][i] < G:
            violations.append(["pinch",i+1])
    if verdict == "safe":
        need(max(obj["J"][1]) <= 28*G, "flux limit")
        need(max(obj["cw"][1]) <= limit(tlo)*G, "scale limit")
        need(min(obj["ndp"][0]) >= G, "pinch limit")
        need(max(obj["dp"]) <= G, "drop limit")
        need(cp <= Q(1,2), "product limit")
    elif verdict == "unsafe":
        need(violations and obj["violation"] in violations, "ray violation")
    else:
        need(violations, "missing violation")
    return violations


def strings(seq):
    return list(map(str, seq))


def design_check(d, want):
    need(d == {"A":strings(want[0]), "boost":strings(want[1])}, "design")


def check_point(w, at, d, r=R, status="safe", raw=False):
    fields(w, "at cell design recovery"+(" uncapped_sec" if raw else "")+
           (" violations textbook" if status=="blind" else ""), "point schema")
    need(w["at"] == strings(at), "point inputs")
    need(w["recovery"] == str(r), "recovery")
    design_check(w["design"],d)
    vs = verify_cell(w["cell"],tuple((x,x) for x in at),d,r,status,w.get("uncapped_sec"))
    if status == "blind":
        need(vs == w["violations"] and ["flux",1] in vs, "blind violations")
    if status == "grade":
        need(["flux",1] in vs, "next grade")
    return w["cell"]


def blindness(body):
    fields(body,"average exit_check")
    cases = (("average",(Q(42),Q(31),Q(3,50)),U,Q(12,25)),
             ("exit_check",(Q(38),Q(28),Q(1,25)),((Q(6,5),)*8,ZERO),R))
    for key,at,d,r in cases:
        w = body[key]
        check_point(w,at,d,r,"blind")
        calc = w["textbook"]
        fields(calc,"J beta cw cw_exit ndp dp cp verdict", "calculator schema")
        need(calc["verdict"]=="safe", "calculator verdict")
        s,t,e = at
        q = F*(1-r)
        m = F*s*(1+r*99*e/(100-99*e))
        j = 25*F*r/8
        u = (F+q)/2
        f = 1+j/(film(t)*flow_factor(u,False))+Q(1,2**30)
        wbeta = ends(f)[1]
        ndp = ends(j/(d[0][0]*factor(t,True))-Q(1,2**30))[0]
        wall,tail = (ends(wbeta*m/x)[1] for x in (u,q))
        dp, cp = ends(K*F**2)[1], ends(wall*B/(ndp+B))[1]
        for name,v in zip(("J","beta","cw","cw_exit","ndp","dp","cp"),(j,wbeta,wall,tail,ndp,dp,cp)):
            need(calc[name] == str(v), "calculator "+name)
        need(j < 28 and ndp > 1 and wall < limit(t) and dp < 1 and cp < Q(1,2), "average safety")
        if key == "exit_check":
            need(tail < limit(t) and B*tail/(ndp+B) < Q(1,2), "exit safety")
        else:
            need(["scaling",8] in w["violations"], "tail crossing")
    return 2


def partition(root, tree, count):
    """Recover closed cells by bisection. The traversal must be a bijection."""
    cells = []
    def visit(box,node,depth):
        need(depth <= 48, "tree depth")
        if type(node) is int:
            need(node == len(cells), "leaf index")
            cells.append(box)
            return
        i,l,h = vector(node,3,"node")
        need(type(i) is int and 0 <= i < len(box), "split axis")
        a,b = box[i]
        mid = (a+b)/2
        for child,x in ((l,(a,mid)),(h,(mid,b))):
            visit(box[:i]+(x,)+box[i+1:],child,depth+1)
    visit(root,tree,0)
    need(len(cells)==count, "coverage")
    return cells


def cliff(body):
    fields(body,"design rays recovery")
    design_check(body["design"],U)
    need(body["recovery"]==str(R),"recovery")
    directions = {
        "combined":(MID,(Q(42),Q(19),Q(1,10))),
        "temperature":((HOT[0],Q(25),HOT[2]),(HOT[0],Q(31),HOT[2])),
        "px_mixing":(COLD[:2]+(Q(1,50),),COLD[:2]+(Q(4,25),)),
        "salinity":(COLD,(Q(42),)+COLD[1:])}
    rays = body["rays"]
    fields(rays," ".join(directions),"directions")
    count = 0
    for name,(start,end) in directions.items():
        ray = rays[name]
        fields(ray,"from to safe_to unsafe_from relative_width safe unsafe","ray schema")
        need(ray["from"]==strings(start) and ray["to"]==strings(end),"ray inputs")
        l,h = rat(ray["safe_to"]),rat(ray["unsafe_from"])
        need(0 < l < h < 1 and 256*(h-l) <= l, "cliff width")
        need(ray["relative_width"] == str(h/l-1), "relative width")
        for status,x,y in (("safe",Q(0),l),("unsafe",h,Q(1))):
            region = ray[status]
            fields(region,"cells tree")
            cells = region["cells"]
            need(type(cells) is list, "ray cells")
            parts = partition(((x,y),),region["tree"],len(cells))
            for w,(seg,) in zip(cells,parts):
                box = tuple(tuple(sorted(a*(1-v)+b*v for v in seg)) for a,b in zip(start,end))
                verify_cell(w,box,U,R,status)
                count += 1
    return count


def staged(body):
    fields(body,"box cells claims designs points recovery tree")
    need(body["box"] == [strings(x) for x in DOMAIN], "uncertainty box")
    need(body["recovery"] == str(R), "recovery")
    fields(body["designs"],"uniform staged_booster")
    design_check(body["designs"]["uniform"],U)
    design_check(body["designs"]["staged_booster"],ISD)
    fields(body["cells"],"uniform staged_booster")
    base = body["cells"]["uniform"]
    upgrade = body["cells"]["staged_booster"]
    need(type(base) is list and type(upgrade) is list and len(base)==len(upgrade),"paired cells")
    regions = partition(DOMAIN,body["tree"],len(base))
    need(all(any(b[i]!=DOMAIN[i] for b in regions) for i in range(3)), "three axes")
    tests = {
        "uniform_nominal": (MID,U), "uniform_cold": (COLD,U), "uniform_hot": (HOT,U),
        "uniform_booster_nominal": (MID,(U[0],BOOST)),
        "uniform_next_grade_hot": (HOT,((Q(11,10),)*8,ZERO)),
        "staged_nominal": (MID,ST), "staged_cold": (COLD,ST),
        "staged_booster_nominal": (MID,ISD), "staged_booster_cold": (COLD,ISD),
        "overboost_nominal": (MID,((Q(1),)*3+(Q(9,5),)*5,ZERO[:3]+(Q(8),)+ZERO[:4]))}
    fields(body["points"]," ".join(tests),"point set")
    pts = {}
    for name,(at,d) in tests.items():
        pts[name] = check_point(body["points"][name],at,d,R,
                                "grade" if "grade" in name else "safe", name=="overboost_nominal")
    for box,x,y in zip(regions,base,upgrade):
        verify_cell(x,box,U,R,"safe")
        verify_cell(y,box,ISD,R,"safe")
        need(y["sec"][1] < x["sec"][0], "pointwise SEC")
        need(y["J"][1][0] < x["J"][0][0], "pointwise lead")
    ref = pts["uniform_nominal"]["sec"][0]
    cold = pts["uniform_cold"]["sec"][0]
    hot = pts["uniform_hot"]["J"][0][0]
    peak = max(m["sec"][1] for m in upgrade)
    def saving(orig,after):
        need(0 < after < orig, "nonpositive saving")
        return str(Q((orig-after)*G//orig,G))
    expected = dict(booster_worst_sec=peak, uniform_worst_sec_at_least=cold,
                    worst_case_cut_booster=saving(cold,peak),
                    nominal_cut_staged=saving(ref,pts["staged_nominal"]["sec"][1]),
                    nominal_cut_booster=saving(ref,pts["staged_booster_nominal"]["sec"][1]),
                    everywhere_cut_booster=str(ends(1-max(Q(y["sec"][1],x["sec"][0])
                                                           for x,y in zip(base,upgrade)))[0]),
                    uniform_lead_flux_at_least=hot,
                    booster_lead_flux_at_most=max(y["J"][1][0] for y in upgrade),
                    booster_any_flux_at_most=max(max(y["J"][1]) for y in upgrade),
                    lead_improvement_everywhere=min(x["J"][0][0]-y["J"][1][0] for x,y in zip(base,upgrade)))
    need(expected["booster_any_flux_at_most"] < hot, "peak margin")
    need(body["claims"]==expected, "comparison claims")
    return len(regions)


# General schedule relaxation. One pass compares all grouped boosts with
# earlier boosts. A separate pass charges them at the latest possible flow.
BRINE, PRODUCT, CAPACITY = Q(11,2), Q(9,2), Q(28,25)
PX = BRINE*(1-DRAIN)
HP = (F-PX)/EP
FIX = 2*(F/EB-HP)
OFFSET = BRINE-2*Z*PX
MINIMUM = [max(BRINE,F-i*CAPACITY) for i in range(9)]
GROUPS = [[2,3],[4,5],[6,8]]
SCALE = 36*PRODUCT


def means(path):
    return [(a+b)/2 for a,b in zip(path,path[1:])]


class Obstruction:
    def __init__(self, at):
        s,t,e = at
        self.k, self.osm, self.s = film(t), alpha(t), s
        self.a = ends(Q(9,5)*factor(t,True),2**40)[1]
        l = B*self.a*limit(t)/25
        self.masses = [s*F+(PRODUCT*s-8*l)*e*99/(100-99*e)-i*l for i in range(9)]
        need(self.masses[-1] > F*s > 300 and self.a < Q(11,5), "floor domain")

    def integral(self,w):
        fields(w,"ln beta mu nu gibbs sec","integral schema")
        z,u,mu,nu,g,h = [rat(w[key]) for key in ("ln","beta","mu","nu","gibbs","sec")]
        need(z > 0 and exponential(z,True) <= F/BRINE < exponential(z+Q(1,G),False), "logarithm")
        need(g == ends(self.osm*self.s*F*z/SCALE)[0], "Gibbs")
        # log((1+v)/(1-v)) <= 2v(1+v^2/(3(1-v^2))).
        v = CAPACITY/(2*BRINE+CAPACITY)
        y = z/(1+v*v/(3*(1-v*v)))
        min_exp = beta(25*BRINE*y/8,BRINE,self.k,False)
        need(1 < u <= min_exp < u+Q(2,G), "Jensen")
        salt = self.osm*self.masses[-1]
        osmotic = salt*y*u
        need(osmotic >= g*SCALE, "osmotic comparison")
        hydraulic = osmotic+25*PRODUCT**2/(8*self.a)+K*sum(x**3 for x in means(MINIMUM))
        tail = BRINE+CAPACITY/2
        pout = 1+salt/tail-K*tail**2/2
        need(0 <= nu <= 1/EB and Z*nu <= mu <= 1/EB and F*mu <= HP+PX*nu, "dual prices")
        lower = (FIX+nu*OFFSET+mu*hydraulic+(mu-Z*nu)*BRINE*pout)/SCALE
        need(g < h <= lower < h+Q(2,G), "analytic floor")
        return h

    def compare_path(self,head,boosts,values,exclude):
        path = [F]+row(values)
        for i,(q,r) in enumerate(zip(path,path[1:])):
            head += sum(lift for lift,group in zip(boosts,GROUPS) if group[0]==i+1)
            need(4 < r <= q, "floor flow")
            if q-r < CAPACITY:
                compare(q,r,head,self.a,self.osm,self.masses[i],self.k,True,"floor")
            head -= K*(q+r)**2/4
        if exclude:
            need(path[-1] > BRINE, "insufficient head")
        return path

    def necessary(self,w):
        budget = rat(w["floor"])*SCALE
        fields(w["head"],"P q","head schema")
        ref = val(w["head"]["P"])
        self.compare_path(ref,(0,0,0),w["head"]["q"],True)
        base = FIX+ref*HP
        slopes = [MINIMUM[j-1]/EB-HP for _,j in GROUPS]
        need(min(slopes) > 0 and base+16*min(slopes) >= budget, "unbounded boosts")
        leaves = w["leaves"]
        need(type(leaves) is list,"floor leaves")
        parts = partition(((Q(0),Q(16)),)*3,w["tree"],len(leaves))
        for box,leaf in zip(parts,leaves):
            l,h = zip(*box)
            if type(leaf) is int and leaf == 0:
                need(base+sum(a*b for a,b in zip(l,slopes)) >= budget, "linear floor")
                continue
            fields(leaf,"P q q2","floor leaf")
            p,p2 = pair(leaf["P"])
            self.compare_path(p,h,leaf["q"],True)
            trace = self.compare_path(p2,h,leaf["q2"],False)
            medium = [max(x,y) for x,y in zip(trace,MINIMUM)]
            for pressure,flows,tag in ((p2,MINIMUM,"high head cost"),(p,medium,"middle cost")):
                # For p <= p2 the comparison provides extra flow lower bounds.
                drop = K*sum(u*u for u in means(flows))
                recovered = Z*(BRINE*(pressure+sum(h)-drop)+2*PX)-BRINE
                pumps = sum(b*flows[end-1] for b,(_,end) in zip(l,GROUPS))
                need(FIX+HP*pressure+(pumps+max(0,pressure*PX-recovered))/EB >= budget, tag)
        return len(parts)


def floor(body):
    fields(body,"recovery A_max boost_cap groups points")
    need(body["recovery"]==str(R),"recovery")
    need(body["A_max"]=="9/5" and body["boost_cap"]=="16" and body["groups"]==GROUPS, "floor class")
    fields(body["points"],"nominal cold_saline","floor points")
    total = 0
    for name,at in (("nominal",MID),("cold_saline",COLD)):
        w = body["points"][name]
        fields(w,"at floor analytic head tree leaves design best_found gap_design gap_best_found "
                 "relative_gap_design relative_gap_best_found","floor schema")
        need(w["at"]==strings(at),"floor inputs")
        proof = Obstruction(at)
        target = rat(w["floor"])
        need(proof.integral(w["analytic"]) < target, "strengthening")
        for label,d in (("design",ISD),("best_found",ALT)):
            left,right = pair(check_point(w[label],at,d)["sec"])
            need(target < left <= right < target*(Q(31,30) if label=="design" else Q(61,60)), "gap size")
            need(w["gap_"+label]==strings((left-target,right-target)), "absolute gap")
            need(w["relative_gap_"+label]==str(right/target-1), "relative gap")
        total += proof.necessary(w)
    return total


def reject_number(_):
    raise Invalid("number type")


def unique(items):
    d = dict(items)
    need(len(d)==len(items),"duplicate key")
    return d


def strict_types(v):
    if type(v) is list:
        for x in v:
            strict_types(x)
    elif type(v) is dict:
        for x in v.values():
            strict_types(x)
    else:
        need(type(v) in (int,str),"scalar type")


def encode(d):
    return json.dumps(d,sort_keys=True,separators=(",",":")).encode("ascii")


def replay(name, raw, pinned=True):
    need(name in PINS,"file name")
    try:
        root = json.loads(raw.decode("ascii"),object_pairs_hook=unique,
                          parse_float=reject_number,parse_constant=reject_number)
        fields(root,"certificate constants body sha256","envelope")
        need(root["certificate"]==name,"certificate name")
        digest = root.pop("sha256")
        calculated = hashlib.sha256(encode(root)).hexdigest()
        need(digest==calculated,"digest")
        if pinned:
            need(calculated==PINS[name],"pin")
        strict_types(root)
        need(root["constants"]==CONTRACT,"constants")
        domain_checks()
        check = dict(zip(PINS,(blindness,cliff,staged,floor)))[name]
        return check(root["body"])
    except Invalid:
        raise
    except (ValueError, TypeError, ArithmeticError, KeyError, IndexError, RecursionError, AttributeError) as exc:
        raise Invalid("malformed") from exc


def manifest(base):
    wanted = {"README.md","FINDINGS.md","PROOF.md","verify_desal_certs.py",
              "desal_engine.py","mutation_tests.py"} | {"certs/"+k+".json" for k in PINS}
    files = {p.relative_to(base).as_posix() for p in base.rglob("*") if p.is_file()}
    need(files==wanted|{"SHA256SUMS"}, "manifest coverage")
    expected = "".join(hashlib.sha256((base/p).read_bytes()).hexdigest()+"  "+p+"\n" for p in sorted(wanted))
    need((base/"SHA256SUMS").read_bytes()==expected.encode("ascii"), "manifest digest")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--unpinned",action="store_true",help="check internal digests and proofs without release pins or manifest")
    cli.add_argument("files",nargs="*",type=Path,help="optional individual certificate paths")
    opts = cli.parse_args()
    root = Path(__file__).resolve().parent
    try:
        paths = opts.files or [root/"certs"/(n+".json") for n in PINS]
        for path in paths:
            need(path.suffix==".json","file name")
            count = replay(path.stem,path.read_bytes(),not opts.unpinned)
            print("PASS",path.stem,count,flush=True)
        if not opts.files and not opts.unpinned:
            manifest(root)
            print("PASS SHA256SUMS")
    except (Invalid,OSError) as exc:
        print("REJECT",exc,file=sys.stderr)
        return 1
    return 0


if __name__=="__main__":
    sys.exit(main())
