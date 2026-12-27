#!/usr/bin/env python3
"""Independent verifier. Shares no code with the solver: reads only architectures/profiles JSON, uses its
own water-activity thermodynamics, its own flux-law residuals, its own quadrature, an adaptive
re-integration in the area coordinate and a two-point boundary-value collocation solve.
Usage: independent_thermo_verifier.py profiles.json [out.json]. Exit 0 iff every design passes and every
tampered copy is rejected."""
import copy, json, sys
from pathlib import Path
import numpy as np
from scipy.integrate import simpson, solve_ivp, solve_bvp
from scipy.optimize import brentq

RG, TK, M_W, V_W, V_S, M_S = 8.314462618, 298.15, 0.01801528, 18.07e-6, 20.0e-6, 0.058443
NU = V_W / M_W


def ln_aw(m):
    m = np.asarray(m, float); I = np.sqrt(m)
    osm = 1 - 0.3915 * I / (1 + 1.2 * I) + (0.0765 + 0.2664 * np.exp(-2 * I)) * m + 0.00127 * m * m
    return -2 * m * M_W * osm


def ln_as(m):
    """2 ln(m gamma) from the closed Pitzer expression."""
    m = np.asarray(m, float); I = np.sqrt(m)
    f = -0.3915 * (I / (1 + 1.2 * I) + np.log1p(1.2 * I) * 2 / 1.2)
    b = 2 * 0.0765 + 2 * 0.2664 / (4 * m) * (1 - np.exp(-2 * I) * (1 + 2 * I - 2 * m))
    return 2 * (np.log(m) + f + m * b + 1.5 * 0.00127 * m * m)


def osm(m): return -RG * TK * ln_aw(m) / V_W
def gibbs(w, s): return RG * TK * (w / M_W * ln_aw(s / w) + s * ln_as(s / w))     # J, solvent + solute potentials
def volume(w, s): return w * NU + s * V_S
def conc(m): return m / (NU + V_S * m)
def molal(c): return c * NU / (1 - V_S * c)
def grams_per_litre(w, s): return s * M_S / volume(w, s)


class Mem:
    def __init__(s, p):
        s.A = p["A_lmh_bar"] / 3.6e6 / 1e5; s.B = p["B_lmh"] / 3.6e6; s.k = p["km"]
        s.K = p["S_um"] * 1e-6 / p["D"]; s.fr = p["dpdz"] * p["u"] * p["h"] / 2

    def faces(s, J, Js, cf, cs):
        """Wall concentrations implied by the film and support transport solutions."""
        q = Js / J; e = np.exp(J / s.k)
        cw = q + (cf - q) * e
        ci = conc(q*NU) if cs is None else q + (cs - q) * np.exp(-J * (s.K + 1 / s.k))
        return cw, ci

    def residual(s, J, Js, mf, ms, dP):
        cw, ci = s.faces(J, Js, conc(mf), None if ms is None else conc(ms))
        r1 = J - s.A * (dP - osm(molal(cw)) + osm(molal(ci)))
        r2 = Js - s.B * (cw - ci)
        return r1 / J, r2 / Js

    def solve(s, mf, ms, dP):
        cf = conc(mf); cs = None if ms is None else conc(ms)
        def js(J):                                         # Js from r2 = 0, linear for counterflow
            e = np.exp(J / s.k); g = 0.0 if cs is None else np.exp(-J * (s.K + 1 / s.k))
            if cs is None:
                q = cf*e/(J/s.B+e)
                for _ in range(6):
                    q = cf*e/(J/s.B+e-V_S*q/(1+V_S*q))
                return J*q
            return J * s.B * (cf * e - cs * g) / (J + s.B * (e - g))
        def f(J):
            a = js(J); cw, ci = s.faces(J, a, cf, cs)
            return J - s.A * (dP - osm(molal(cw)) + osm(molal(ci)))
        J = brentq(f, 1e-12, s.A * (dP if ms is None else (dP - osm(mf) + osm(ms)) * 1.01) + 1e-11, xtol=1e-20, rtol=1e-13)
        return J, js(J)


def verify(name, d, deep=True):
    """Return dict of checks {name: (ok, value)}."""
    C = {}; ph = d["phys"]; mem = Mem(ph); st = d["streams"]; rep = d["reported"]
    F, B, P = (np.array(st[k], float) for k in "FBP"); pw, ps = st["perm"]; dist = st["dist"]
    def put(k, ok, v): C[k] = (bool(ok), float(v))
    # ---- conservation and end states
    put("water conservation", abs(F[0] - B[0] - P[0]) / F[0] < 1e-10, abs(F[0] - B[0] - P[0]) / F[0])
    put("salt conservation", abs(F[1] - B[1] - P[1]) / F[1] < 1e-10, abs(F[1] - B[1] - P[1]) / F[1])
    put("feed is 35 g/L", abs(grams_per_litre(*F) / 35 - 1) < 1e-9, grams_per_litre(*F))
    put("brine is 250 g/L", abs(grams_per_litre(*B) / 250 - 1) < 1e-9, grams_per_litre(*B))
    Vp = volume(*P); u = 1 / Vp / 3.6e6
    area = area_active = 0.0; Dloss = Whyd = permw = perms = 0.0
    worst = dict(flux=0.0, dW=0.0, dS=0.0, clos=0.0, re=0.0, area=0.0); pmax = 0.0; pmin = 1e9
    dG_mod = 0.0
    for md in d["modules"]:
        a = np.array(md["nodes"], float); m, L = a[:, 0], a[:, 1]
        # quadrature coordinate follows the node layout: equal steps in m, or graded as t^2 from the first node
        g = m[:-1] - m[1:]
        if len(g) > 3 and abs(g[1] / g[0] - 1) < 1e-6: x = -m; jac = 1.0
        else: x = np.sqrt(np.maximum(0, (m[0] - m) / (m[0] - m[-1]))); jac = 2 * x * (m[0] - m[-1])
        if md["kind"] in ("oaro", "ro"):
            Ar, Ph, Ps, J, Js = a[:, 2], a[:, 3], a[:, 4], a[:, 5], a[:, 6]
            ro = md["kind"] == "ro"
            ms = None if ro else (m * L - md["Ds"]) / (L - md["Dw"])
            dP = Ph - Ps
            r1, r2 = mem.residual(J, Js, m, ms, dP); worst["flux"] = max(worst["flux"], np.abs(r1).max(), np.abs(r2).max())
            dA = L / (m * J / NU - Js) * jac
            S = m * L
            worst["area"] = max(worst["area"], abs(simpson(dA, x=x) / (Ar[-1] - Ar[0]) - 1))
            worst["dW"] = max(worst["dW"], abs(simpson(J / NU * dA, x=x) / (L[-1] - L[0]) - 1))
            worst["dS"] = max(worst["dS"], abs(simpson(Js * dA, x=x) - (S[-1] - S[0])) / S[-1])
            vL = volume(L, S)
            if ro:
                mp = Js / J * NU
                loc = J * (dP - osm(m) + osm(mp)) + Js * (V_S * dP + RG * TK * (ln_as(m) - ln_as(mp)))
                gp = simpson(gibbs(J / NU, Js) * dA, x=x); fr = mem.fr
                hyd = vL[-1] * Ph[-1] - vL[0] * Ph[0]; dg = gibbs(L[0], S[0]) + gp - gibbs(L[-1], S[-1])
                permw += L[-1] - L[0]; perms += S[-1] - S[0]
            else:
                V, VS = L - md["Dw"], S - md["Ds"]; vV = volume(V, VS)
                loc = J * (dP - osm(m) + osm(ms)) + Js * (V_S * dP + RG * TK * (ln_as(m) - ln_as(ms)))
                fr = 2 * mem.fr
                hyd = vL[-1] * Ph[-1] - vL[0] * Ph[0] + vV[0] * Ps[0] - vV[-1] * Ps[-1]
                dg = gibbs(L[0], S[0]) - gibbs(L[-1], S[-1]) + gibbs(V[-1], VS[-1]) - gibbs(V[0], VS[0])
                pmin = min(pmin, Ps.min() + 1e5)
            D = simpson((loc + fr) * dA, x=x)
            worst["clos"] = max(worst["clos"], abs(hyd - dg - D) / hyd)
            put(f"{md['name']} local entropy production positive", loc.min() > 0, loc.min()) if loc.min() <= 0 else None
            pmax = max(pmax, Ph.max()); area += Ar[-1] - Ar[0]; area_active += Ar[-1] - Ar[0]
            Dloss += D; Whyd += hyd; dG_mod += dg
            if deep and not ro:                             # adaptive re-integration in the area coordinate
                def rhs(t, y, Dw=md["Dw"], Ds=md["Ds"]):
                    l, s, p1, p2 = y; v, sv = l - Dw, s - Ds
                    j, jsalt = mem.solve(s / l, sv / v, p1 - p2)
                    return [j / NU, jsalt, mem.fr / volume(l, s), -mem.fr / volume(v, sv)]
                y0 = [L[0], S[0], Ph[0], Ps[0]]
                o = solve_ivp(rhs, (Ar[0], Ar[-1]), y0, method="DOP853", rtol=1e-9, atol=[1e-12, 1e-12, 1e-2, 1e-2])
                e = [abs(o.y[0, -1] / L[-1] - 1), abs(o.y[1, -1] / S[-1] - 1), abs(o.y[2, -1] - Ph[-1]) / Ph[-1]]
                worst["re"] = max(worst["re"], *e)
        else:                                               # batch: nodes m, W, area*time, Pin, Ptank, J, js, jk
            th, Pi, PT, J, js, jk = a[:, 2], a[:, 3], a[:, 4], a[:, 5], a[:, 6], a[:, 7]
            Q = d["design"]["j"] / 3.6e6 / 0.10
            dth = L / (m * jk - js) * jac; S = m * L
            worst["area"] = max(worst["area"], abs(simpson(dth, x=x) / (th[-1] - th[0]) - 1))
            worst["dW"] = max(worst["dW"], abs(simpson(jk * dth, x=x) / (L[-1] - L[0]) - 1))
            worst["dS"] = max(worst["dS"], abs(simpson(js * dth, x=x) - (S[-1] - S[0])) / S[-1])
            hyd = simpson((PT * volume(jk, js) + Q * (Pi - PT)) * dth, x=x)
            area_active += th[-1] - th[0]; area += (th[-1] - th[0]) / 0.95; Whyd += hyd; pmax = max(pmax, Pi.max())
            permw += L[-1] - L[0]; perms += S[-1] - S[0]
            if deep:
                for i in range(0, len(m), max(1, len(m) // 4)):
                    w0 = Q / (NU + V_S * m[i])
                    def rb(t, y):
                        j, jj = mem.solve(y[1] / y[0], None, y[2]); return [-j / NU, -jj, -mem.fr / volume(y[0], y[1])]
                    o = solve_ivp(rb, (0, 1), [w0, m[i] * w0, Pi[i]], method="DOP853", rtol=1e-9, atol=1e-13)
                    worst["re"] = max(worst["re"], abs((w0 - o.y[0, -1]) / jk[i] - 1), abs(o.y[2, -1] / PT[i] - 1))
    put("flux law and salt law at every node", worst["flux"] < 1e-7, worst["flux"])
    put("area quadrature", worst["area"] < 1e-5, worst["area"])
    put("water flux integral equals flow change", worst["dW"] < 1e-5, worst["dW"])
    put("salt flux integral equals salt change", worst["dS"] < 1e-5, worst["dS"])
    put("module energy = Gibbs gain + entropy production", worst["clos"] < 1e-5, worst["clos"])
    if deep: put("adaptive re-integration reproduces profiles", worst["re"] < 1e-5, worst["re"])
    put("permeate assembled from modules", abs(permw + dist - P[0]) / P[0] < 1e-9 and abs(perms - ps) <= 1e-9 * F[1],
        abs(permw + dist - P[0]) / P[0])
    put("pressure cap", pmax <= ph["Pmax"] * (1 + 1e-9), pmax / 1e5)
    if pmin < 1e9: put("positive absolute sweep pressure (Pa)", pmin > 0.0, pmin)
    put("membrane area", abs(area / Vp / 86400 / rep["membrane_area"] - 1) < 1e-6, area / Vp / 86400)
    # ---- energy: machine list against the hydraulic work the modules really consume
    pump = sum(h[2] * h[3] for h in d["hydraulic"] if h[1] != "erd"); erd = sum(h[2] * h[3] for h in d["hydraulic"] if h[1] == "erd")
    put("machine work equals module hydraulic work", abs(pump - erd - Whyd) / Whyd < 1e-5, abs(pump - erd - Whyd) / Whyd)
    W = (pump - ph["eta_erd"] * erd) / ph["eta_p"]
    Wm = 0.0
    if dist > 0:
        mo = B[1] / B[0]
        Wm = dist * (-RG * ph["mvr_T"] * ln_aw(mo) / M_W + ph["mvr_h"] * ph["mvr_dT"] / ph["mvr_T"]) / ph["mvr_eta"]
    SEC = (W + Wm) * u; dG = gibbs(*B) + gibbs(*P) - gibbs(*F); wmin = dG * u
    put("SEC recomputed", abs(SEC / rep["SEC"] - 1) < 1e-9, SEC)
    put("w_min recomputed", abs(wmin / rep["wmin"] - 1) < 1e-9, wmin)
    put("second law SEC > w_min", SEC > wmin and rep["SEC"] > rep["wmin"], SEC - wmin)
    put("eta_II recomputed", abs(wmin / SEC - rep["eta_II"]) < 1e-9, wmin / SEC)
    ls = rep["loss"]; tot = sum(ls.values())
    put("losses sum to SEC - w_min", abs(tot / (SEC - wmin) - 1) < 1e-5, tot / (SEC - wmin))
    put("every loss non-negative", min(ls.values()) >= -1e-9, min(ls.values()))
    put("pump and ERD losses", abs(ls["pump"] - (1 - ph["eta_p"]) * W * u) < 1e-8 and abs(ls["erd"] - (1 - ph["eta_erd"]) * erd * u) < 1e-8,
        ls["pump"] + ls["erd"])
    memloss = sum(ls[k] for k in ("viscous_mean_flux", "overpressure_nonuniform_flux", "salt_back_diffusion", "ecp_feed",
                                  "icp_support", "ecp_sweep", "channel_friction"))
    mvrl = Wm * u - (dist > 0) * u * (gibbs(B[0], B[1]) - gibbs(B[0] + dist, B[1]))
    put("MVR losses", abs(sum(ls[k] for k in ls if k.startswith("mvr")) - mvrl) < 1e-8 * SEC, mvrl)
    if not any(x["kind"] == "batch" for x in d["modules"]):
        put("membrane losses match flux-force quadrature", abs(Dloss * u / memloss - 1) < 1e-5, Dloss * u / memloss)
    return C


def two_point_bvp(d):
    """Operate the largest column module as a plant would: feed state fixed at one end, sweep state at the
    other, all outlets unknown. Returns relative error of the predicted outlet molalities."""
    mem = Mem(d["phys"])
    md = max((m for m in d["modules"] if m["kind"] == "oaro"), key=lambda m: m["nodes"][-1][2] - m["nodes"][0][2])
    a = np.array(md["nodes"], float); m, L, Ar, Ph, Ps = a.T[:5]; S = m * L; V, VS = L - md["Dw"], S - md["Ds"]
    A0, dA = Ar[0], Ar[-1] - Ar[0]; sc = np.array([L[-1], S[-1], V[-1], VS[-1], 1e6, 1e5])
    def f(t, Y):
        Y = Y * sc[:, None]; out = np.zeros_like(Y)
        for i in range(Y.shape[1]):
            l, s, v, sv, p, q = Y[:, i]
            j, jj = mem.solve(s / l, sv / v, p - q)
            out[:, i] = [j / NU, jj, j / NU, jj, mem.fr / volume(l, s), -mem.fr / volume(v, sv)]
        return out * dA / sc[:, None]
    bc = lambda a_, b_: np.array([b_[0] - L[-1] / sc[0], b_[1] - S[-1] / sc[1], a_[2] - V[0] / sc[2], a_[3] - VS[0] / sc[3],
                                  b_[4] - Ph[-1] / sc[4], b_[5] - Ps[-1] / sc[5]])
    t = np.linspace(0, 1, 13); w = np.array([1.03, 0.98, 1.03, 0.98, 1, 1.0])      # perturbed straight-line guess
    g = np.array([np.interp(t, [0, 1], [y[0], y[-1]]) for y in (L, S, V, VS, Ph, Ps)]) / sc[:, None] * w[:, None]
    o = solve_bvp(f, bc, t, g, tol=1e-6, max_nodes=400)
    if not o.success: return 1.0, 0
    y0, y1 = o.y[:, 0] * sc, o.y[:, -1] * sc
    return max(abs(y0[1] / y0[0] / m[0] - 1), abs(y1[3] / y1[2] / (VS[-1] / V[-1]) - 1)), len(o.x)


def tampered(d):
    def t(fn):
        c = copy.deepcopy(d); fn(c); return c
    def loss(c): c["reported"]["loss"]["icp_support"] *= 0.9
    def sec(c): c["reported"]["SEC"] = 0.9 * c["reported"]["wmin"]; c["reported"]["eta_II"] = 1 / 0.9
    def salt(c): c["streams"]["B"][1] *= 1 + 1e-8
    def press(c):
        for m in c["modules"]:
            for n in m["nodes"]: n[3] *= 1.05
    def S(c): c["phys"]["S_um"] *= 0.5
    def flux(c): c["modules"][0]["nodes"][3][5] *= 1.001
    def area(c): c["reported"]["membrane_area"] *= 0.5
    def pumpw(c): c["hydraulic"][0][3] *= 0.97
    def water(c): c["streams"]["P"][0] *= 1 + 1e-8
    def swap(c): l = c["reported"]["loss"]; l["pump"] -= 0.01; l["ecp_feed"] += 0.01
    return {"loss entry shrunk": t(loss), "SEC below w_min": t(sec), "salt leak 1e-8": t(salt), "pressures +5%": t(press),
            "support S halved": t(S), "one flux +0.1%": t(flux), "area halved": t(area), "one machine -3%": t(pumpw),
            "water leak 1e-8": t(water), "loss moved between categories": t(swap)}


def main():
    prof = json.loads(Path(sys.argv[1] if len(sys.argv) > 1 else "profiles.json").read_text()); ok = True; out = {}
    for name, d in prof.items():
        C = verify(name, d); bad = [k for k, v in C.items() if not v[0]]; ok &= not bad
        out[name] = {k: dict(ok=v[0], value=v[1]) for k, v in C.items()}
        print(f"{name:44s} {len(C) - len(bad)}/{len(C)} checks; SEC {C['SEC recomputed'][1]:.4f}  w_min {C['w_min recomputed'][1]:.4f}  "
              f"salt {C['salt conservation'][1]:.1e}  module closure {C['module energy = Gibbs gain + entropy production'][1]:.1e}  "
              f"re-integration {C['adaptive re-integration reproduces profiles'][1]:.1e}" + (f"  FAILED: {[(k, C[k][1]) for k in bad]}" if bad else ""))
    key = next(k for k, d in prof.items() if d["arch"] == "hybrid" and d["streams"]["dist"] > 0); d = prof[key]
    e, n = two_point_bvp(d); ok &= e < 1e-4
    print(f"two-point BVP (collocation, {n} nodes) on the largest column module: outlet molality error {e:.1e}")
    base = {c for c, v in verify(key, d, deep=False).items() if not v[0]}      # must be empty for a pass
    ok &= not base
    rej = {k: [c for c, v in verify(k, t, deep=False).items() if not v[0] and c not in base] for k, t in tampered(d).items()}
    for k, v in rej.items(): print(f"  tampered: {k:32s} {'rejected by ' + v[0] if v else 'ACCEPTED (verifier failure)'}")
    ok &= all(rej.values())
    out["two_point_bvp_error"] = e; out["tampered_rejected"] = {k: v for k, v in rej.items()}; out["pass"] = bool(ok)
    Path(sys.argv[2] if len(sys.argv) > 2 else "verification_results.json").write_text(json.dumps(out, indent=1, allow_nan=False))
    print("independent verifier", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
