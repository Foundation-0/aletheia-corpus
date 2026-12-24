import json
import subprocess
import hashlib
from pathlib import Path

tool = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py"

portals = [
    {
        "portal": 674,
        "cert_id": "PALOMAR-2026-12-15-000030",
        "title": "Binary stabilizer code upper-bound tables via MacWilliams transform and Rains shadow non-negativity",
        "text": (
            "Discrete coding-theory linear-programming duality over GF(2)^n: enumerator polynomials A(x,y) "
            "and dual B(x,y) via binary Krawtchouk / MacWilliams transform, Rains shadow polynomial S_d(C) >= 0 "
            "monotonicity and integrality, Grassl-type distance-length elimination rules (monotone_k, le_d, not_code_of_next_n) "
            "and 1,355 exact infeasibility certificates up to blocklength n <= 256 for binary additive stabilizer codes."
        ),
    },
    {
        "portal": 675,
        "cert_id": "PALOMAR-2026-12-15-000037",
        "title": "Poisson-scale exponential tail bounds and birth-death enclosure cuts for weakly reversible jump networks",
        "text": (
            "Weakly reversible directed complex graphs on integer lattice stocks with polynomial falling-factorial "
            "transition intensities scaled by volume V; stopped martingale compensation identity (jumpExposure vs markedBetween), "
            "uniform finite Lyapunov factorial supermartingale test over box rate intervals [exp(-r), exp(r)], "
            "discounted occupation inequality yielding uniform Poisson-scale tail (1+H)*exp(-(1-zeta)*V*R*log(R)) "
            "and almost-sure nonexplosion, plus reversible 1D birth-death cut enclosures and stationary tail ratio bounds."
        ),
    },
    {
        "portal": 676,
        "cert_id": "PALOMAR-2026-12-15-000019",
        "title": "Sharp extremal coefficient bound 2/e for nonvanishing holomorphic unit-disk functions via subordination",
        "text": (
            "Extremal complex analysis optimization on bounded nonvanishing holomorphic functions f: D -> D\\{0}: "
            "universal sharp Taylor coefficient bound |a_n| <= 2/e for all n >= 1 via Horowitz-Krzyz subordination "
            "to zero-free singular inner atomic covering map exp((z^n - 1)/(z^n + 1) * log(1/a_0)) and Laguerre polynomial "
            "extremality characterization equality_iff at rotated unimodular points."
        ),
    },
    {
        "portal": 677,
        "cert_id": "PALOMAR-2026-12-15-000017",
        "title": "Exact maximum perimeter and uniqueness of convex equilateral 16-gons in unit Euclidean diameter",
        "text": (
            "Convex discrete-geometric isoperimetric optimization: maximizing perimeter L(P) over equilateral 16-gons "
            "of Euclidean convex-hull diameter <= 1 via Minkowski difference-body step-origin deficit bound, finite sign-pattern "
            "word enumeration, closure equation projection, and exact degree-12 algebraic root uniqueness in (0.9808, 0.9809) "
            "establishing rigid congruence modulo dihedral symmetry, rotation, and translation plus 10^-90 rational enclosure."
        ),
    },
    {
        "portal": 678,
        "cert_id": "PALOMAR-2026-12-15-000034",
        "title": "Universal GCD-covariance inversion, sparse rational sign decoding, and exact zeta spectral recovery from periodic rounding sums",
        "text": (
            "Exact arithmetic inverse problem for periodic sawtooth fractional-part sums E_a(B,m) = sum a(d)*(m mod d)/d "
            "averaged over common period B!. Complete-period bilinear covariance kernel K(i,j) = (gcd(i,j)^2 - 1)/(12*i*j): "
            "Bertrand-postulate noncancellation |W(2k,R)| >= 1/L(R) yielding universal reference covariance inversion and "
            "calibrated Dirichlet series 1/(F_R(z)*zeta(2z)), plus diagonal-only greedy exact rational sign decoder at cutoff B=2p "
            "using odd harmonic response M_a(p) != 0 recovering multiplicative +/-1 signs and full meromorphic spectrum 1/zeta(2z)."
        ),
    },
]

results = []
for p in portals:
    cmd = ["python3", "-I", "-B", tool, "--title", p["title"], "--text", p["text"], "--json"]
    out = subprocess.check_output(cmd, text=True)
    parsed = json.loads(out)
    results.append({
        "portal": p["portal"],
        "cert_id": p["cert_id"],
        "title": p["title"],
        "interpose": parsed,
    })

out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_palomar_inbound2_dec15.json")
out_bytes = json.dumps(results, indent=2).encode("utf-8")
out_path.write_bytes(out_bytes)
sha = hashlib.sha256(out_bytes).hexdigest()
print(f"Wrote {out_path} sha256={sha}")
for r in results:
    ip = r["interpose"]
    print(f"P{r['portal']} ({r['cert_id']}): keys={list(ip.keys())}")
    if "pillars" in ip:
        print("  pillars:", ip["pillars"])
    if "pillar_hits" in ip:
        print("  pillar_hits:", ip["pillar_hits"])
    if "rag_hits" in ip:
        print("  rag_top3:", [(h.get("title") or h.get("id"), round(h.get("score", 0), 4)) for h in ip["rag_hits"][:3]])
    elif "hits" in ip:
        print("  hits:", ip["hits"][:3])
