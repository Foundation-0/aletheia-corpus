#!/usr/bin/env python3
"""Batch Stage-B (bare-operator) portal interpositions for the conjecture excavation."""
import json, subprocess, sys, os
from pathlib import Path

TOOL = str(Path.home() / "Projects/expedition/tools/portal_ingest_interpose.py")
OUT = Path(__file__).parent / "interpose"
OUT.mkdir(exist_ok=True)

ITEMS = [
 ("green42_cohn_elkies", "Cohn-Elkies radial Fourier LP sphere-packing upper bound",
  "Let f be a continuous radial admissible function on R^n with Fourier transform fHat. Suppose f(x) <= 0 for ||x|| >= 2 and fHat(t) >= 0 for all t, f(0)=fHat(0)=1. Then sphere packing density in R^n is at most f(0)/2^n times unit-ball volume, a linear program over radial Schwartz functions. Lattice packings in dimension 8 and 24 attain the bound via modular-form Fourier certificates."),

 ("bukh_independent_distances", "Algebraically independent distance graph chromatic lower bound via spectral signs",
  "For a set D of positive reals, build graph G_d(D) on R^d with edges between points at Euclidean distance in D; chi_d(D) is its chromatic number. For each odd k there exist k algebraically independent positive reals D with chi_4(D) >= 1 + (k+1)/24, disproving a dimension-only bound. Proof uses balanced sign vectors s in {-1,1}^k of coordinate sum one, weights w_s = sum s_i t_i, an involution s -> 2e_i - s giving w_s + w_{s'} = 2 t_i, and a spectral measure on the algebraic plane; forbidden lengths are transcendental."),

 ("moore_graph_57", "Regular graph diameter 2 girth 5 eigenvalue multiplicity bound",
  "A d-regular graph with diameter 2 and girth 5 has exactly d^2+1 vertices. Its adjacency matrix A satisfies A^2 + A - (d-1)I = J (all-ones), so eigenvalues other than d are roots of x^2 + x - (d-1) = 0. Integrality of eigenvalue multiplicities forces d in {2,3,7,57}. Existence of a 57-regular such graph on 3250 vertices is open."),

 ("erdos934_htd", "Edge-count threshold for two far edges under max degree, line-graph diameter",
  "Let h_t(d) be the least m such that every graph with m edges and maximum degree <= d contains two edges at graph distance >= t (equivalently line graph diameter > t). Known: h_1(d)=d+1 for d!=2; 4 h_2(d) <= 5 d^2 + 4 with equality for even d; h_3(3)=23; 2 h_t(d) <= 3 d^t + 2; h_3(4) >= 71; liminf h_3(d)/d^3 >= 253/225; for fixed t>=2 liminf h_t(d)/d^t >= 1. Exact h_t(d) open."),

 ("erdos866_fibonacci", "Sum-free triangle-free set extremal cardinality bounded by Fibonacci count",
  "Call E subset of {1..n} free if no a<b<c in E satisfy a+b=c (triangle-free / sum-free). Let F(i)=fib(i+2) with F(i+2)=F(i)+F(i+1), and z(n) = #{F(i) <= n}. Then any free E subset of {1..n} has |E| <= z(n), and the Fibonacci set itself is free, so the extremal cardinality equals the number of Fibonacci numbers up to n, growing like log_phi(n)."),

 ("pisot_plastic_komornik", "Pisot number minimal polynomial lower bound plastic constant root",
  "A Pisot number is a real algebraic integer theta > 1 whose conjugates all lie strictly inside the unit disk. The smallest Pisot number is the plastic constant, the real root of x^3 - x - 1 = 0 (approx 1.3247); Siegel proved no Pisot number lies below it, via Cauchy-integral comparison of low-order coefficients of Q and its reverse polynomial. Komornik studied square-Pisot numbers and beta-expansion gap structure near the golden ratio phi = (1+sqrt5)/2."),

 ("golden_partition_chainstar", "Comparison-sort linear-extension halving balanced triple probability threshold",
  "In sorting a partial order by comparisons, let N be the number of linear extensions. A golden partition chooses an initial comparison and an adaptive second so that for each outcome the extensions remaining after the first plus after the second is at most N. For an element x incomparable to a chain y_1<...<y_s, with p_j = Pr(y_j precedes x) and rho = p_1, a balanced-triple criterion gives a golden partition when the crossing probability straddles 1/2 at adjacent chain elements with decrement <= 1-rho; regimes rho>=1/2, 1/3..1/2, and rho<1/3 with a half-balanced side are resolved, general case open. Related to the 1/3-2/3 conjecture."),

 ("spherical_cap_discrepancy", "Unit-sphere distance-product cap-excess leading term cube root",
  "On the unit sphere S^2, for n points X and a query point w define distanceProduct(X,w) = prod_i ||w - X_i||. The cap excess at scale t counts points within squared-distance 4t minus n*t. The minimal possible maximum distance product a(n) satisfies a leading-term lower bound (3 b n^2 / 2)^(1/3) under an exponential budget exp(b)*a, linking spherical cap discrepancy to a cube-root growth law."),

 ("han_spherical_harmonics", "Homogeneous harmonic polynomial orthonormal basis sphere Lp norm exponent",
  "On the unit sphere S^n in R^{n+1}, a homogeneous degree-k polynomial p is harmonic when the sum of its pure second derivatives (Laplacian) vanishes. Harmonic polynomials of degree k form a finite-dimensional space with an orthonormal basis under the surface L^2 inner product. The L^p norm of a degree-k harmonic polynomial is bounded by a power of k with exponent max( (n-1)/2 * (1/2 - 1/p), n*(1/2 - 1/p) - 1/2 )."),

 ("erdos1155_triangle_removal", "Random greedy triangle-removal terminal edge count exponent three-halves",
  "Start from the complete graph K_n. Repeatedly choose a uniformly random remaining triangle and delete its three edges until the graph is triangle-free; let f(n) be the number of edges remaining. It is conjectured E[f(n)] is asymptotic to n^{3/2} up to constants and f(n) = O(n^{3/2}) almost surely; the exponent 3/2 with n^{o(1)} slack is known via differential-equation method for random greedy processes."),

 ("erdos_purdy_spherical_triangles", "Sphere point-triangle count with prescribed side-length ratios",
  "For a finite set P of points on the unit sphere in R^3 and positive reals a,b,c, count triples {x,y,z} of P for which there exists a scale t>0 with dist(x,y)=t*a, dist(y,z)=t*b, dist(z,x)=t*c, i.e. triangles similar to a fixed side-ratio triple. Extremal questions ask for the maximum or minimum of this similar-triangle count over n-point configurations on the sphere."),

 ("erdos213_integer_distance", "Planar point set integer pairwise distances no three collinear no four cocircular",
  "Ask whether for every n >= 4 there exist n points in the Euclidean plane, no three on a line and no four on a circle, such that all pairwise distances are integers. The best known construction attains n = 7."),
]

def run(key, title, text):
    cmd = [sys.executable, "-I", "-B", TOOL, "--title", title, "--text", text, "--json"]
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", CUDA_VISIBLE_DEVICES="", WEIGHTS="0")
    r = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=180)
    raw = r.stdout.strip()
    (OUT / f"{key}.json").write_text(raw)
    try:
        data = json.loads(raw)
    except Exception as e:
        print(f"### {key}: PARSE_FAIL {e}\n{r.stderr[:300]}\n{raw[:300]}")
        return
    hits = []
    for p in data.get("pillar_matrix", []):
        if p.get("hit"):
            prims = ",".join(f"{m['primitive']}({m['count']})" for m in p.get("matched_primitives", []))
            nodes = [n["title"][:70] for n in p.get("archive_nodes", [])][:2]
            hits.append((p["pillar"], p["score"], prims, nodes))
    print(f"### {key}  pillars_hit={data.get('pillars_hit')}/{data.get('pillars_total')}")
    for pillar, score, prims, nodes in sorted(hits, key=lambda x: -x[1]):
        print(f"    [{pillar}] score={score} prims={prims}")
        for n in nodes:
            print(f"        node: {n}")
    # top-level rag hits if present
    for k in ("rag_hits","interpose_hits","top_hits","collisions"):
        if k in data and isinstance(data[k], list):
            print(f"    {k}: {len(data[k])} entries")
    print()

for key, title, text in ITEMS:
    run(key, title, text)
