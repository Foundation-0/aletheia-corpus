#!/usr/bin/env python3
"""Build the Foundation-0/ground0 public provenance catalog.

Single-pass: re-verify public GitHub inventory via gh, resolve the FIRST
publishing commit for each curated discovery from cached first-add maps
(with gh API fallback), verify each commit + license remotely, enumerate
public Hugging Face artifacts, check ground0 existence + ruleset API,
sanitize, and write JSON / summary / receipt. Read-only on GitHub.
"""
import json, os, re, subprocess, sys, hashlib, fnmatch
from datetime import datetime, timezone
import urllib.request

HOME = os.path.expanduser("~")
PROJ = os.path.join(HOME, "Projects", "expedition")
SCRATCH = os.path.join(PROJ, "scratch")
MAPS = "/tmp/ground0-qwen/maps"
CLONES = "/tmp/ground0-qwen/clones"
ORGS = ["Foundation-0", "Moissanite-Labs", "siliconcordat", "aska-physical", "Proven-Commons"]
USER = "ahrazzle"

FOLDERS = [
    "01-pi-base-polytopes-and-lattices",
    "02-continuum-foundations-and-constructive-limits",
    "03-steklov-schur-and-spectral-galois-descent",
    "04-kahler-geometry-bregman-and-pt-krein",
    "05-strassen-tensors-open-systems-and-lumpability",
    "06-combinatorics-quotient-lp-and-formal-mathematics",
    "07-hyperspheric-geometry-and-quantization",
    "08-inference-kernels-and-silicon-architectures",
    "09-verification-epistemology-and-audit-methods",
    "10-historical-mathematics-and-heritage-bridges",
    "11-bio-digital-swarms-and-collaborative-fabrics",
]

def gh(*args):
    p = subprocess.run(["gh", *args], capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr

def gh_json(*args):
    rc, out, err = gh(*args)
    if rc != 0:
        return None
    try:
        return json.loads(out)
    except Exception:
        return None

def to_utc_z(s):
    if not s:
        return None
    s = s.strip()
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
    except Exception:
        return s
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# ---------------------------------------------------------------- inventory
def build_inventory():
    inv = {}
    counts = {}
    for org in ORGS:
        data = gh_json("api", "--paginate", f"orgs/{org}/repos?per_page=100&type=public") or []
        n = 0
        for r in data:
            if r.get("private") is False:
                inv[r["full_name"]] = r
                n += 1
        counts[org] = n
    data = gh_json("api", "--paginate", f"users/{USER}/repos?per_page=100&type=owner") or []
    n = 0
    for r in data:
        if r.get("private") is False:
            inv[r["full_name"]] = r
            n += 1
    counts[USER] = n
    return inv, counts

def fork_ahead(inv):
    """Return {fork_full: ahead_by} for public forks with public parents."""
    ahead = {}
    for full, r in inv.items():
        if not r.get("fork"):
            continue
        meta = gh_json("api", f"repos/{full}")
        if not meta:
            continue
        parent = meta.get("parent") or {}
        pfull = parent.get("full_name")
        if not pfull or parent.get("private") is not False:
            ahead[full] = None  # parent private/unknown -> never inspect
            continue
        pbranch = parent.get("default_branch", "main")
        fbranch = meta.get("default_branch", "main")
        powner = pfull.split("/")[0]
        fowner = full.split("/")[0]
        cmp_ = gh_json("api", f"repos/{pfull}/compare/{powner}:{pbranch}...{fowner}:{fbranch}")
        ahead[full] = (cmp_ or {}).get("ahead_by")
    return ahead

# ---------------------------------------------------------------- maps
def load_map(repo):
    f = os.path.join(MAPS, repo.replace("/", "_") + ".tsv")
    rows = []
    if os.path.exists(f):
        for line in open(f):
            parts = line.rstrip("\n").split("\t")
            if len(parts) >= 4:
                rows.append({"path": parts[0], "sha": parts[1],
                             "ad": parts[2], "cd": parts[3],
                             "subj": parts[4] if len(parts) > 4 else ""})
    return rows

INTERNAL_PATH_RE = re.compile(r"(PREREG-|track-s\d|AUDIT-|EXP-Q|KG-|SOP-|CS-\d|W10-OBS|/home/|Track\s+S\d)", re.I)

def clean_path(p):
    return not INTERNAL_PATH_RE.search(p)

def match_files(rows, specs):
    out = []
    for row in rows:
        p = row["path"]
        if not clean_path(p):
            continue
        for s in specs:
            if s.endswith("/"):
                if p.startswith(s):
                    out.append(row); break
            elif "*" in s:
                if fnmatch.fnmatch(p, s):
                    out.append(row); break
            elif p == s:
                out.append(row); break
    return out

def api_first_commit(repo, path):
    """Fallback: oldest commit touching path via gh API pagination."""
    page = 1
    last = None
    while page <= 20:
        data = gh_json("api", f"repos/{repo}/commits?path={path}&per_page=100&page={page}")
        if not data:
            break
        last = data[-1]
        if len(data) < 100:
            break
        page += 1
    if not last:
        return None
    c = last.get("commit", {})
    return {"sha": last["sha"],
            "ad": to_utc_z(c.get("author", {}).get("date")),
            "cd": to_utc_z(c.get("committer", {}).get("date"))}

def resolve_commit(repo, specs, rows):
    cands = match_files(rows, specs)
    if cands:
        cands.sort(key=lambda r: (r["ad"] or "9999", r["cd"] or "9999", r["sha"]))
        best = cands[0]
        files = sorted({r["path"] for r in cands if r["sha"] == best["sha"]})
        return {"sha": best["sha"], "ad": to_utc_z(best["ad"]),
                "cd": to_utc_z(best["cd"]), "files": files[:8], "src": "map"}
    for s in specs:
        if "*" not in s and not s.endswith("/"):
            fc = api_first_commit(repo, s)
            if fc:
                fc["files"] = [s]; fc["src"] = "api"
                return fc
    return None

def verify_commit(repo, sha):
    data = gh_json("api", f"repos/{repo}/commits/{sha}")
    if not data:
        return None
    c = data.get("commit", {})
    return {"ad": to_utc_z(c.get("author", {}).get("date")),
            "cd": to_utc_z(c.get("committer", {}).get("date"))}

# ---------------------------------------------------------------- curated discoveries
# key_files specs: exact path, dir prefix (trailing /), or fnmatch glob.
E = []
def add(slug, title, folder, repo, keys, tier, oracle, summary, pr=None):
    E.append(dict(slug=slug, title=title, topic_folder=folder, origin_repo=repo,
                  key_specs=keys, novelty_tier=tier, oracle_type=oracle,
                  summary=summary, pr_or_issue_number=pr))

F01, F02, F03, F04, F05, F06, F07, F08, F09, F10, F11 = FOLDERS

# 01 lattices / rigidity / polytopes
add("incentre-rigidity-nd", "Closed-form rigidity of the n-dimensional incentre contact framework", F01,
    "Foundation-0/incentre-lattices", ["results/rigidity-nd/"], "N2", "exact-Q",
    "Proves a closed-form rigidity and elasticity law for the n-dimensional incentre contact framework for every n>=3, with finite checks for n=2..8. Verified by a replayable certificate and independent checker via make verify-rigidity.")
add("incentre-cab6-packing", "Calcium hexaboride boron-framework packing attainment", F01,
    "Foundation-0/incentre-lattices", ["results/cab6-packing/"], "N1", "exact-Q",
    "Certifies attainment of the radius-ratio packing limit for the CaB6 boron framework within the incentre lattice construction. Verified by an exact certificate, PROOF.md and a standalone replay verifier.")
add("incentre-fold-honeycombs", "Incentre fold construction lands on uniform honeycombs and FCC close packing", F01,
    "Foundation-0/incentre-lattices", ["results/fold-2d/", "results/fold-3d-cubic/", "results/fold-close-packing/", "results/fold-continuous-fcc/"], "N1", "exact-Q",
    "Shows the single incentre fold rule carried into 2D, 3D and continuous FCC paths lands on uniform honeycombs and close packings. Verified by per-result certificates, hand proofs and independent path checkers.")
add("rigid-realizations-l880-all-real", "All 880 complex realizations of the L880 framework made real", F01,
    "Foundation-0/rigid-realizations", ["rigid_realizations_l880_pr_bundle/results/"], "N2", "exact-Q",
    "Chooses bar lengths so all 880 complex realizations of the 10-vertex L880 minimally rigid framework are real, improving the prior Maple-certified lower bound of 860, with all-real results for L2288 and L12-3904. Verified by exact rational certificates replayed by independent checkers.", pr=14)
add("vitruvian3d-access-geometry", "Occupied fraction versus unbounded access in sphere-octahedral frameworks", F01,
    "Foundation-0/vitruvian3d", ["research/"], "N1", "exact-Q",
    "Establishes geometric results on equal occupied fraction coexisting with different unbounded-access directions and reduced expansion cost under separate layer switching. Verified by written proofs and replayable boundary certificates; human mathematical review still pending.")
add("fibral-rigidity-cfrp", "Continuum CFRP truss homogenization and specific-rigidity limits", F01,
    "aska-physical/fibral-rigidity", ["PROOF.md", "results/"], "N1", "exact-Q",
    "Extends the incentre unit-spring rigidity theory to physical axial CFRP struts with area-graded tow allocations and specific-rigidity limits on the bridged cross-polytope. Verified by PROOF.md and primary-datasheet tensile/modulus benchmarks.")

# 02 continuum foundations
add("continuum-periodic-table-invariants", "Periodic Table of Invariants exact verifier", F02,
    "Foundation-0/continuum", ["periodic-table-invariants/"], "N1", "exact-Q",
    "A standard-library-only verifier recomputes and byte-checks 16 invariant entries (PT-01..PT-16) backed by 82 exact integer/Fraction checks. Verified by a standalone test suite and CI on Python 3.11/3.12/3.13.", pr=12)
add("continuum-galactic-shadow-duality", "Galactic shadow duality and crossover-horizon N*", F02,
    "Foundation-0/continuum", ["studies/galactic-shadow-duality/"], "N1", "Lean4",
    "Unifies eventual-dominance crossover horizons into a galactic-shadow duality with an explicit crossover horizon N* and a 15/15 portfolio. Verified by 12 pure-Init Lean 4.36 theorems plus a pure int/Fraction verifier.", pr=13)
add("continuum-curvature-triad-crossover", "CAT(-1)/CAT(0)/CAT(+1) curvature triad and sparse-transform crossover", F02,
    "Foundation-0/continuum", ["studies/curvature-triad-and-transform-crossover/"], "N1", "exact-Q",
    "Constructs exact witnesses for the CAT(-1)/CAT(0)/CAT(+1) curvature triad and a sparse-transform crossover law across 9/9 field continuum datasets (p<0.01). Verified by pure int/Fraction witnesses with scoped float64 empirical benchmarks.", pr=20)
add("continuum-exact-bareiss-psd", "Exact Bareiss certificate that diagonal dominance implies PSD", F02,
    "Foundation-0/continuum", ["studies/exact-bareiss-diagdom-psd/"], "N1", "Lean4",
    "Proves in pure-Init Lean that diagonal dominance implies positive semidefiniteness using exact Bareiss fraction arithmetic, with Schur-complement elimination. Verified by constructive kernel proofs and a zero-float Python replay.")
add("continuum-double-slit", "Double-slit continuum expedition certificate", F02,
    "Foundation-0/continuum", ["expedition-double-slit-continuum/"], "N1", "empirical",
    "Records a double-slit continuum expedition with a replayable certificate tying the interference pattern to the single-continuum transformation framework. Verified by an offline certificate checker.")

# 03 Steklov / Schur / spectral
add("spectral-inertia-ropt-envelope", "R_opt projected-inertia envelope and Stieltjes-Hankel indefinite bounds", F03,
    "Foundation-0/spectral-inertia", ["lean/", "README.md"], "N2", "exact-Q",
    "Proves a guarded scale-invariant two-regime envelope bounding projected positive inertia (R_opt) and exact rational Stieltjes-Hankel indefinite bounds for arbitrary non-commuting Hermitian sums. Verified by a zero-float Fraction library with independent replay; Theorem A1 confirmed N2.")
add("continuum-schur-omitted-gauge-invariance", "Two-loop omitted-variable Schur defect and orthogonal gauge invariance", F03,
    "Foundation-0/continuum", ["studies/schur-omitted-gauge-invariance/"], "N2", "Lean4",
    "Proves orthogonal gauge invariance of the two-loop omitted-variable Schur-complement defect in pure-Init Lean 4.36 (propext, Quot.sound only, zero Classical.choice/sorryAx). Verified by constructive kernel proofs and exact pure-Q witnesses.")
add("continuum-taylor-ad-schur-inertia", "Taylor-tower AD Schur inertia challenge", F03,
    "Foundation-0/continuum", ["studies/taylor-tower-ad-schur-inertia/"], "N1", "Lean4",
    "Formalizes a Taylor-tower almost-definite Schur inertia challenge in pure-Init Lean with an exact witness verifier. Verified by kernel-checked proofs and a standalone replay.")
add("continuum-schur-hagedorn-counterterm", "Schur-Hagedorn cutoff counterterm identity", F03,
    "Foundation-0/continuum", ["studies/schur-hagedorn-cutoff-counterterm/"], "N1", "exact-Q",
    "Derives and certifies an exact Schur-complement Hagedorn cutoff counterterm identity. Verified by a pure int/Fraction certificate and standalone test replay.")
add("cave-shadow-gauge-obstruction", "Cave-shadow gauge obstruction theorem", F03,
    "Foundation-0/cave-expedition", ["studies/cave-shadow-gauge-obstruction/"], "N2", "Lean4",
    "Proves a gauge-shadow obstruction for cave-shadow tomography in Lean with a crosscheck oracle. Verified by kernel-checked proofs plus an independent exact crosscheck.")
add("optifab-schur-metrology-closure", "OptiFab Schur metrology closure audit", F03,
    "aska-physical/optifab", ["studies/schur-metrology-closure/"], "N1", "exact-Q",
    "Closes a Schur-complement metrology loop for the optifab checked stack with an exact certificate and oracle. Verified by an R5 audit replay and certificate checks.")

# 04 Kahler / Bregman / PT-Krein
add("weft-geodesic-shunting", "Geodesic shunting plasmid capability transfer", F04,
    "Moissanite-Labs/weft", ["docs/program/experiments/e13-geodesic-shunting-plasmid-2026-11-12/"], "N1", "empirical",
    "Records a geodesic-shunting plasmid experiment transferring capabilities along weight-space geodesics under checkable bounds. Verified by a preregistered experiment record with exact replayable certificates.")

# 05 Strassen / tensors / open systems / lumpability
add("math0-ultrametric-tensor-rank-witnesses", "Ultrametric, 2-adic and tensor-rank exact witnesses", F05,
    "Foundation-0/math0", ["studies/ultrametric-tensor-rank-witnesses/"], "N2", "exact-Q",
    "Establishes a finite-n tensor-rank floor R^4>=n^9, Monna ball-slab contiguity, Kozyrev-Haar wavelets, a Tutte-Coxeter SPFA witness and a triple-independent Dyck refutation of Gao-Gu Conjecture 4.12. Verified by exact Z/Q witnesses and 12 pure-Init Lean 4.36 theorems.", pr=53)
add("sililoop-loop-dynamics", "Zero-KV recurrent looping, Riccati-Cayley damping and ultrametric MoE cache", F05,
    "Moissanite-Labs/sililoop", ["README.md", "include/", "sililoop/"], "N1", "C11",
    "Packages 0-byte-KV upper-layer recurrent looping, a contractive Riccati-Cayley orbit damper (rho<phi^-1), norm-gated adaptive halting and a HYST_2 ultrametric MoE cache with Kirchhoff conservation. Verified by cross-language 0-ULP C11/C++20/Python parity and 3-mode isolated CPU tests.", pr=1)
add("weft-v2-weight-invariants", "Weft v2 pure-Init weight-space invariants", F05,
    "Moissanite-Labs/weft-loom", ["experiments/weft-v2-gemini-carbon-2026-11/", "weft-v2-gemini-carbon-2026-11/"], "N1", "Lean4",
    "Formalizes pure-Init Lean invariants for the Weft v2 weight-space transport experiment. Verified by kernel-checked invariants alongside the recorded experiment.")

# 06 combinatorics / quotient-LP / formal mathematics
add("math0-lean-oeis-corpus", "153 kernel-checked Lean results consolidating OEIS and formal-conjectures", F06,
    "Foundation-0/math0", ["lean/Math0.lean", "CONTENTS.md", "results/"], "N1", "Lean4",
    "Consolidates 153 Lean-kernel-checked results: 74 conjectures settled, 55 first formal proofs, 17 independent formal proofs and 7 misformalizations found, each against a frozen statement. Verified by the Lean kernel with an independent difficulty assessor per result.")
add("math0-ag4q-z-polynomial-counterexamples", "Sub-million affine AG(4,q) Z-polynomial log-concavity counterexamples", F06,
    "Foundation-0/math0", ["studies/affine-zpoly-counterexample/"], "N2", "Lean4",
    "Disproves Proudfoot-Xu-Young Z-polynomial log-concavity down to |E|=782,242 via an explicit 651-spread parallelism of PG(3,25). Verified by pure Z/Q arithmetic and a 62-theorem pure-Init Lean 4.36 suite.", pr=51)
add("math0-spectral-combinatorial-witnesses", "Minimal P4-blowup spectral refuters and chromatic log-concavity failures", F06,
    "Foundation-0/math0", ["studies/spectral-combinatorial-exact-witnesses/"], "N2", "exact-Q",
    "Constructs a minimal 102-vertex rank-4 lambda_2=17 refuter with 97/98-vertex asymmetric/symmetric minimals, a Vandermonde Fourier minor witness and 58/58 even-cycle chromatic log-concavity failures at 9/4. Verified by exact integer search and 12 pure-Init Lean 4.36 theorems.", pr=53)
add("quotient-lp-duality", "Certified quotient-LP and monotone-deficit synthesizer", F06,
    "Foundation-0/quotient-lp-bounds", ["verify.py", "PROOF.md", "verify_independent.py"], "N2", "exact-Q",
    "Synthesizes globally 1-step-consistent lower bounds on discrete transition systems via quotient-LP duality with zero duality gap on three instances (155, 717/2, 80) and 11 floor-rounding proofs. Verified by two independent pure-Fraction checkers with SHA256SUMS-pinned certificates.", pr=8)
add("timecut-duality-threshold", "Sharp time-cut duality threshold N_min=18", F06,
    "Foundation-0/quotient-lp-bounds", ["timecut_duality/"], "N2", "Lean4",
    "Proves P_N=T_N for 2<=N<=17 with a sharp threshold N_min=18 (P_18=D_18=107/3>35, 71 crossing pairs) and an N=19 integer gap 38>37. Verified by 30 pure-Init Lean 4.36 theorems and a pure-Q simplex certificate.", pr=10)
add("exact-farkas-delsarte-bench", "Exact Farkas-Delsarte Krawtchouk LP benchmark", F06,
    "Foundation-0/quotient-lp-bounds", ["studies/exact_farkas_delsarte_bench/"], "N1", "exact-Q",
    "Benchmarks binary Delsarte Krawtchouk LPs (n,d)=(2m,m) for 16..40, an N=48 quotient LP (535/4) and a 355/113 four-node Farkas cone. Verified by AST-guarded pure Z/Q arithmetic with a pinned certificate SHA-256.", pr=9)
add("gfq-code-bounds", "Certified minimum-distance bounds for GF(7)/GF(9) linear codes", F06,
    "Foundation-0/gfq-codes", ["results/"], "N1", "exact-Q",
    "Certifies minimum-distance bounds for open entries in the best-known linear-code tables over GF(7) and GF(9), each with a replayable PROOF.md and recomputable generator matrices. Verified by exact finite-field arithmetic and independent certificate replay.")
add("permutation-sums-certificates", "Exact permutation-sum certificates through n=20", F06,
    "Foundation-0/permutation-sums", ["verify.py", "results/certificate.json", "PROOF.md"], "N1", "exact-Q",
    "Recomputes derangement counts, menage numbers, three rook boards and a 3x3 rational unitary, exiting 0 only when the certificate matches. Verified by Python-stdlib replay under -O with a false-check test.")
add("finite-state-recurrence-proofs", "Finite certificates for eleven published array recurrences", F06,
    "Foundation-0/finite-state-proofs", ["PROOF.md", "results/"], "N1", "exact-Q",
    "Supplies finite certificates for eleven published recurrences counting binary rectangular arrays with exactly/at most one occupied horizontal or antidiagonal edge, widths 2-7. Verified by exact integer code and small exhaustive enumeration; proofs of existing formulas, not new sequences.")
add("proven-commons-anthology", "Proven Commons Lean anthology audit", F06,
    "Foundation-0/proven-commons", ["Anthology.lean", "audit.json"], "N1", "Lean4",
    "Collects Lean builds of 18 Proven-Commons protocol/codec packages with 1,200+ kernel-checked theorems and zero sorry, recording proved/named specification ratios. Verified by a whole-anthology audit.json and per-package Lean builds.")
add("proven-commons-utf8-verified", "UTF-8 validator proved against its written specification", F06,
    "Proven-Commons/utf", ["Main.lean", "Utf8.lean"], "N1", "Lean4",
    "Rewrites UTF-8 validation in Lean and proves the code follows its written specification (35/35 named spec theorems). Verified by kernel-checked proofs and CI replay under the Proven Commons verified bar.")
add("proven-commons-rfc3339-verified", "RFC 3339 date-time parser proved against specification", F06,
    "Proven-Commons/rfc", ["Main.lean"], "N1", "Lean4",
    "Rewrites the RFC 3339 date-time parser in Lean with 252 theorems and 32/32 named specification proofs. Verified by kernel-checked proofs and CI replay.")
add("formal-open-problem-atlas", "Formal open-problem atlas with axiom verification", F06,
    "Foundation-0/cave-expedition", ["studies/formal-open-problem-atlas/"], "N1", "Lean4",
    "Builds a Lean atlas of open problems with a typed taxonomy, atlas graph and axiom-verification module. Verified by kernel-checked proofs and a standalone atlas verifier.")
add("soko-verified-mcp", "Domain-general formal-systems verified-bar MCP server", F06,
    "ahrazzle/soko", ["evidence/", "README.md"], "N1", "C11",
    "An MCP server and C++20 verification/search/prover toolkit implementing the Proven-Commons verified bar across arbitrary discrete state systems, certifying all 66 original PuzzleScript rooms. Verified by dated certificate evidence and trilogy corpus-parity replay.")

# 07 hyperspheric geometry / quantization
add("point-charges-n7-n8-certification", "384-bit Krawczyk-Bareiss certification of n=7 and n=8 charge equilibria", F07,
    "Foundation-0/point-charges", ["certificates/", "studies/"], "N2", "exact-Q",
    "Certifies 44/44 equilibria for n=7 and 51>49 for n=8 via 384-bit Krawczyk and Bareiss exact arithmetic with an axial Milnor-8 flat-point unfolding, isolating the float64 cancellation collapse. Verified by pure Z/Q certification with independent replay.", pr=25)
add("juno-polar-vortex-riesz", "Juno JIRAM PJ4 polar vortex polygons versus spherical Riesz equilibria", F07,
    "Foundation-0/point-charges", ["studies/jupiter-polar-vortex-riesz-equilibria/"], "N1", "exact-Q",
    "Cross-checks NASA Juno JIRAM PJ4 circumpolar vortex polygons against spherical Riesz E_1 and Fekete equilibria. Verified by pure-Q S^2(Q) Euler/symmetry verification.", pr=30)
add("siliquant-a16-lattice-quantization", "A_16 [16,11,4] SECDED lattice quantization with proved rounding bounds", F07,
    "Moissanite-Labs/siliquant", ["bounds/", "README.md", "lean/"], "N1", "exact-Q",
    "Develops A_16 extended-Hamming [16,11,4] SECDED lattice quantization with proved rounding floors/ceilings (Shannon floor, best scalar quantiser, lattice-cell shape worth), QuadLPT, zero-drift gauges and MXFP8 cliff protection. Verified by exact bound computations, held-out certificates and Lean proofs.")
add("holosphere-cayley-so3-full-cover", "Single-step Cayley SO(3) full-cover theorem", F07,
    "Moissanite-Labs/holosphere", ["*HoloSphereInvariants*", "lean/"], "N2", "Lean4",
    "Proves that one Cayley step on ||omega||<=1 covers 100% of SO(3) and A_5 with zero 180-degree pole, since the rotation angle is phi=4*arctan||omega|| and every involution sits at finite ||omega||=1. Verified as a pure-Init Lean 4.36 theorem with a +/-I-invariant adjoint readout.", pr=1)

# 08 inference kernels / silicon architectures
add("holosphere-cayleysu2-silicon", "Trig-free rational CayleySU2 beats RoPE at 4x length on zero-spill sm_86", F08,
    "Moissanite-Labs/holosphere", ["cuda/", "README.md"], "N1", "CUDA",
    "A trig-free pure-rational CayleySU2 rotation runs inside 27/27 zero-spill sm_86 kernels and beats RoPE-2D-nGPT by -11.31% equal-wall-clock BPB at T=2048 (4x length) at 0.80x mJ/tok. Verified on live RTX 3080 Laptop silicon with honest in-distribution scope notes.", pr=1)
add("silikernels-zero-spill-foundry", "Bare-metal zero-spill Ampere sm_86 and AVX-512 kernel foundry", F08,
    "Moissanite-Labs/silikernels", ["README.md", "*.cu", "exact16_freivalds_secded/"], "N1", "CUDA",
    "Rewrites A_16 lattice-quantization, Block-H4 Walsh-Hadamard fusion and full-model inference kernels as bare-metal sm_86 PTX/SASS and Intel AVX-512 with zero register spills, including holonomy scan, Cayley2x2, dp4a22, IMMA K=64 and 0-ULP tree reduction. Verified by ptxas/SASS receipts (0 B stack/spill, 0 LDL/STL) and exact parity tests.", pr=3)
add("holoemit-verified-compiler", "Lean-verified zero-spill sm_86 PTX and AVX-512 micro-compiler", F08,
    "Moissanite-Labs/holoemit", ["lean/", "HoloEmit/"], "N2", "Lean4",
    "A dependency-free Lean 4.36 verified zero-spill micro-compiler emits sm_86 PTX 7.5 and 16-lane AVX-512 C11 with end-to-end lowering soundness and exhaustive A_16 SECDED proofs (2048 codewords, 32768 SEC states, 245760 DED states). Verified by 24 pure-Init theorems, cold leanchecker replay and offline ptxas/gcc parity.", pr=1)
add("silitok-fail-closed-contracts", "Fail-closed tokenizer contracts and 262K CPU-PLE DMA", F08,
    "Moissanite-Labs/silitok", ["README.md", "include/", "silitok/"], "N1", "C11",
    "Enforces a fail-closed bos_token_id=2 contract (blocking a ~6.45-nat WikiText-2 collapse), a Neumaier token-weighted NLL accumulator and a 262K-vocabulary CPU-PLE async double-buffered DMA with bit-exact parity. Verified by cross-language C11/C++20/Python 0-ULP parity and 3-mode isolated tests.", pr=1)
add("silitrain-zero-backprop-es", "Zero-backpropagation evolutionary-strategies training and prefix hoisting", F08,
    "Moissanite-Labs/silitrain", ["README.md", "silitrain/"], "N1", "empirical",
    "A zero-dependency 0-byte-backprop ES training, prefix-hoisting, functor-adapted valve and calibration library for quantized/recurrent LLMs. Verified by deterministic pure-Python core algorithms and calibration gates with leak-safe eval contracts.", pr=1)
add("siliqwen-1-0-release", "SiliQwen 1.0 4.5-bpw A_16 flagship release", F08,
    "Moissanite-Labs/siliqwen", ["README.md", "siliqwen/verify_v2.py"], "N1", "CUDA",
    "Ships SiliQwen 1.0 at 4.5 bpw with an A_16 anchor, WT2 PPL 13.9783, GSM8K Pass@1 9.38%, zero SECDED errors and 0.0 reload diff, published as ahrazzle/SiliQwen-1.0. Verified by green CI, a held-out Pareto suite and an independent non-Claude external audit.", pr=1)
add("siligemma-formab-release", "SiliGemma-4-E2B Form A/Form B zero-spill releases", F08,
    "Moissanite-Labs/siligemma", ["README.md"], "N1", "CUDA",
    "Ships SiliGemma-4-E2B Form A (drop-in) and Form B (anchor-free bare-metal sm_86) with 20/20 zero-spill kernels, a 0-byte-KV L25..L33 K=2 44-layer recurrent loop (rho_hat=0.1062) and zero SECDED across 142M codewords. Verified by green CI and live-silicon receipts; published as ahrazzle/SiliGemma-4-E2B-FormA and FormB-Native.", pr=1)
add("silqing-v1-release", "Silqing V1 zero-spill Inkling-2-Mini engine", F08,
    "Moissanite-Labs/silqing", ["README.md", "verify_silqing.py"], "N1", "CUDA",
    "Ships Silqing V1 with 166 zero-spill ptxas entries, 8.58e-6 B=1 logit parity, a static arena with 0-byte dynamic decode allocation and a HYST_2 ultrametric cache at 94.79% hit / 95.20% chatter cut. Verified on RTX 3080 Laptop sm_86 with NVML throughput/energy receipts; published as ahrazzle/Silqing.", pr=1)
add("silisense-zoh-obstruction", "NVML ~10 Hz zero-order-hold power-telemetry obstruction", F08,
    "Moissanite-Labs/silisense", ["README.md"], "N1", "empirical",
    "Shows GA104M NVML board power updates at ~10 Hz zero-order-hold steps versus ~1 kHz RAPL MSRs, so high-rate polling yields >90% zero increments and IAAFT surrogates inflate phase-dispersion scores to 31-446 sigma. Verified by live silicon telemetry with an actionable resampling remedy; also records HoloSphere-V2 6.30x faster / 5.97x lower-energy signatures.", pr=1)
add("silistack-reproducibility-dag", "Moissanite Labs stack reproducibility manifest and DAG planner", F08,
    "Moissanite-Labs/silistack", ["stack_manifest.json", "README.md"], "N1", "methodology",
    "Pins an 8-layer LLM stack as an acyclic DAG of 13 public repositories with a SHA-256 manifest and a host-readiness verifier. Verified by silistack doctor/plan CLI runs under 3x isolated -I CPU replay.", pr=1)
add("siliconcordat-loom-hardware-theory", "Siliconcordat Layer-1 hardware theory and verification limits", F08,
    "siliconcordat/loom", ["scripts/verify_convergences.py", "README.md"], "N1", "exact-Q",
    "Derives hardware physics, formal-verification limits and weight-subspace math from measured bottlenecks with roofline arithmetic and analytical verification scripts. Verified by convergence verifiers and exact replay; contains no RTL/drivers so theory never blocks delivery.")

# 09 verification epistemology / audit methods
add("aletheia-verification-method", "Aletheia ten-gate adversarial verification method and novelty taxonomy", F09,
    "Foundation-0/aletheia", ["THEORY.md", "spec/"], "N1", "methodology",
    "Defines a portal-driven discovery framework with ten verification gates, an N0/N1/N2 novelty taxonomy requiring mechanism-first prior-art search, and seven gate-integrity contracts. Verified by clean-room replay, independent advocate/observer passes and executable audit modules.")
add("cave-expedition-ledger", "Cave Expedition independent adversarial verification ledger", F09,
    "Foundation-0/cave-expedition", ["verification/outside/", "README.md"], "N1", "methodology",
    "An umbrella cross-domain cartography and independent adversarial verification ledger linking each claim to its proof in both directions. Verified by outside advocate/independent checkers and dated certificate artifacts.")
add("point-charges-lean-compiler", "Exact-rational certificate compiler to pure-Init Lean", F09,
    "Foundation-0/point-charges", ["*.lean", "lean/"], "N1", "Lean4",
    "Compiles cleared exact-rational equilibrium identities and Cayley S^3<->S^2 bridges into zero-Mathlib pure-Init Lean 4.36 kernel theorems. Verified by kernel checking with zero sorryAx and dual mutation tests.", pr=27)
add("proving-grounds-credit-ledger", "Proving Grounds public proof-priority credit ledger", F09,
    "Proven-Commons/proving-grounds", ["lean/CheckAst.lean", "README.md"], "N1", "methodology",
    "A public ledger of who proved what first, where each accepted Lean 4 proof carries a credit record movable to an earlier proof via GitHub evidence. Verified by Python-stdlib + Lean core AST checking and GitHub Actions replay.")
add("f0-claim-ledger", "Foundation0 open discovery and claim-check ledger", F09,
    "Foundation-0/f0", ["data/certificate.artifact.json", "docs/data/ledger.json"], "N1", "methodology",
    "An open, sourced record of advances made by people and digital intelligence together, with each claim tagged by how far it has been checked and credited to both. Verified by replayable artifact certificates and public claim-to-proof links.")
add("gravity-formal-claims", "Machine-checked Lean formalization of gravity scaling claims", F09,
    "Foundation-0/gravity", ["formal/"], "N1", "Lean4",
    "Formalizes MOND/superfluid-dark-matter scaling claims (C-01/C-02/C-04/C-09) and Jeans/Machian/quasar wave derivations in stock Lean 4 Init. Verified by kernel-checked proofs; honestly scoped as known-framework reproductions, not new fundamental physics.")
add("exoplanets-frontier-claims", "Exoplanets Frontier epistemic claims ledger and transit pipeline", F09,
    "Foundation-0/exoplanets-frontier", ["CLAIMS.md", "METHODS.md", "results/convergence_certificates.json"], "N1", "empirical",
    "Tracks every empirical/methodological claim with VERIFIED/FALSIFIED/CONJECTURE/KNOWN labels, quantitative evidence and SHA-256-pinned artifacts, over a two-stage alias-resolving BLS and 8-gate vetter on TESS Sectors 1-107 and Gaia DR3. Verified by convergence certificates and reproducible transit checks.")
add("overdue-data-pilot", "Overdue-data metascience pilot on unreleased deposited datasets", F09,
    "Foundation-0/overdue-data", ["README.md", "results/"], "N1", "empirical",
    "Pilot finds 10 of 694 ProteomeXchange datasets cited in 500 early-2025 papers still unreleased after 18 months (2%, 10 papers), with GEO nearly solving the problem. Verified by reproducible accession checks; claimed and not yet human-reviewed.")

# 10 historical mathematics / heritage bridges
add("bayt-al-hikma-heritage-operators", "Classical Arabic heritage exact-operator atlas and crown engines", F10,
    "Foundation-0/bayt-al-hikma", ["*ClassicalHeritageAtlas*", "*HeritageExactOperators*", "arabic-continuum/"], "N1", "Lean4",
    "Pins a primary-corpus atlas and K_10 operator mesh across ten classical scholars (17 theorems) and formalizes five crown engines (20 theorems): al-Tusi curl annihilation, al-Kashi L=1/625 cubic Banach contraction, al-Khayyam cubic discriminant, Ibn al-Haytham quartic rainbow caustic and grounded-Laplacian Schur complements. Verified by pure-Init Lean 4.36 theorems and pure-Q certifiers.", pr=14)
add("ramanujan-exact-unifications", "Ramanujan exact structural unifications under one algebraic lens", F10,
    "Foundation-0/ramanujan", ["certificates/", "README.md"], "N1", "exact-Q",
    "Bridges four verified strands of Ramanujan mathematics via Schur-complement fiber elimination, Krein inertia, PGL(2,Q[[q]]) cross-ratio invariance, Euler-Witt Hankel filtrations and exact integer orthogonality. Verified by a zero-dependency pure-stdlib suite separating classical prior art (N0) from verified unifications (N1).")

# 11 bio-digital swarms / collaborative fabrics
add("asma-identifiability-proofs", "Project Asma identifiability and negative-control Lean proofs", F11,
    "Foundation-0/project-asma", ["formal/"], "N1", "Lean4",
    "Formalizes identifiability proofs, negative controls, subspace-flag proofs and a floating-selection crushing gate in stock Lean 4.35 for platinum-refractory HGSOC signature research. Verified by kernel-checked proofs with a pinned axiom audit; research only, not clinical advice.")
add("virtual-human-asma-graphs", "Virtual Human reusable graph work supporting Project Asma", F11,
    "Foundation-0/virtual-human", ["formal/", "docs/project-asma-integration.md"], "N1", "Lean4",
    "A Foundation-0 development fork adding reusable graph work and a floating-selection/crushing-gate Lean proof supporting Project Asma. Verified by an integration/validation record and kernel-checked proofs (original fork work).")
add("weft-loom-proof-gated-cells", "Proof-gated cells with symmetric null-space invariants", F11,
    "Moissanite-Labs/weft-loom", ["experiments/proof-gated-cells-2026-11-13/", "experiments/proof-gated-cells-e12-nullspace/", "experiments/verified-graft-2026-11-13/"], "N1", "Lean4",
    "Records proof-gated cell and verified-graft experiments adding capabilities under checkable bounds with symmetric null-space Lean invariants. Verified by preregistered experiment records, kernel-checked invariants and replayable certificates.")
add("cave-natural-pattern-tomography", "Natural-pattern tomography and cave-shadow falsifications", F11,
    "Foundation-0/cave-expedition", ["studies/natural-pattern-cave-shadows/"], "N1", "exact-Q",
    "Records four empirical tomography and cave-shadow falsification arcs alongside exact zero-float Z/Q operators for natural-pattern error feedback. Verified by a CPU-only pure-stdlib offline verifier and receipt.")
add("optifab-plant-gate", "OptiFab PlantGate comparator-checked formal specification", F11,
    "aska-physical/optifab", ["formal/"], "N1", "Lean4",
    "Specifies and proves a PlantGate for the optifab checked datacenter stack with a reviewer-approved challenge file and bar.toml SHA-256 pinning. Verified by lake comparator checking each proof proves exactly the written statement.")
add("abios-agent-wire", "ABIOS token-aware shared-state agent command wire", F11,
    "Moissanite-Labs/abios", ["SPEC-ABIOS-3.md", "README.md", "scripts/protean-abios/"], "N1", "methodology",
    "Defines ABIOS/3, a token-aware shared-state command wire for agents with a POST session handshake, plus ABIOS/1 canonical JSON packets with a stdlib validator and fixtures. Verified by reproducible benchmarks and a reference implementation.")
add("synbios-forge", "Synbios human-agent development workspace", F11,
    "Moissanite-Labs/synbios", ["README.md", "docs/vision.md"], "N1", "methodology",
    "A working v0.1 reference implementation letting people define tasks, grant agent permissions, collect changes with test evidence and record human review, with web/HTTP/CLI/SQLite surfaces. Verified by a local reference implementation and the SYM-3 wire-compression spec.")
add("spliceware-evolutionary-cell", "Spliceware self-bootstrapping evolutionary cell substrate", F11,
    "Moissanite-Labs/spliceware", ["docs/", "mithrax-splicing-session/"], "N1", "C11",
    "Captures a discovery session moving from text-patching agents to a self-bootstrapping 1,088-byte evolutionary cell gossiping over UDP, with compilable C11 substrate generations. Verified by an immutable evidentiary record and compilable extracted code.")
add("siliconcordat-mde", "Siliconcordat Layer-5 structural code-editing MCP protocol", F11,
    "siliconcordat/mde", ["README.md", "src/"], "N1", "methodology",
    "A Layer-5 protocol and local tool broker letting agents read/trace/edit/verify/commit code through exact syntax spans with read-before-write and test-file protection. Verified by software-enforced gates over JSON-RPC/MCP instead of prompt rules.")
add("warp-drive-modeld", "Warp verified model-adapter loading and sandboxed agent execution", F11,
    "Moissanite-Labs/warp-drive", ["src/warp_modeld/certificate.py", "README.md"], "N1", "methodology",
    "A Layer-3 OS layer isolating agent tools in Linux sandboxes, verifying local model adapters before they touch GPU memory and giving single-reboot disk recovery. Verified by a model-loader certificate gate (original fork work).")
add("nhanes-bioimpedance-cole", "NHANES 13,276-spectrum Cole-dispersion bioimpedance analysis", F11,
    "Foundation-0/nhanes-bioimpedance", ["certificates/", "README.md"], "N1", "empirical",
    "Analyzes the full 50-frequency bioimpedance spectra of ~13,000 Americans (NHANES 1999-2004) beyond the single 50 kHz number used in published studies, fitting Cole dispersion. Verified by SHA256SUMS-pinned certificates and reproducible spectra checks.")
add("impedence-analyzers", "Artifact-rejecting multi-frequency impedance analyzers", F11,
    "aska-physical/impedence-analyzers", ["results/certificate.json", "README.md"], "N1", "empirical",
    "Translates the 13,276-spectrum Cole-dispersion findings into artifact-rejecting multi-frequency impedance analyzers for structural NDT and clinical BIA. Verified by a results certificate and electrostatic field-geometry checks.")
add("venturi-collars-negative-finding", "Battery-free aeroelastic Venturi collars with a crucial negative finding", F11,
    "aska-physical/venturi-collars", ["results/certificate.json", "README.md"], "N1", "empirical",
    "Designs a battery-free aeroelastic Venturi HVAC sensor collar with tailored carbon-ply reeds and resolves ductricity's central conflict with a crucial negative finding. Verified by a quantitatively checked results certificate against thermodynamic bounds.")

# ---------------------------------------------------------------- HF
def hf_list(kind):
    url = f"https://huggingface.co/api/{kind}?author={USER}&limit=1000"
    try:
        with urllib.request.urlopen(url, timeout=60) as r:
            data = json.load(r)
    except Exception as e:
        return [], str(e)
    out = []
    for m in data:
        if m.get("private") is False or m.get("private") is None:
            out.append({"id": m.get("id") or m.get("modelId"),
                        "private": bool(m.get("private", False)),
                        "pipeline_tag": m.get("pipeline_tag"),
                        "last_modified": m.get("lastModified") or m.get("last_modified")})
    out = [m for m in out if not m["private"]]
    out.sort(key=lambda x: x["id"] or "")
    return out, None

# ---------------------------------------------------------------- leak scan
FORBIDDEN = [
    (r"/home/", "home path"),
    (r"Track\s+S\d", "Track S ID"),
    (r"track-s\d", "track-s path ID"),
    (r"EXP-Q", "EXP-Q ID"),
    (r"KG-", "KG ID"),
    (r"SOP-", "SOP ID"),
    (r"CS-\d", "CS ID"),
    (r"AUDIT-", "AUDIT ID"),
    (r"#45\d\d", "board number"),
    (r"PREREG-", "PREREG ID"),
    (r"W10-OBS", "W10-OBS ID"),
    (r"gho_[A-Za-z0-9]", "token"),
    (r"github_pat_", "token"),
    (r"sk-[A-Za-z0-9]{16}", "secret"),
]
def leak_scan(obj):
    hits = []
    def walk(o, path=""):
        if isinstance(o, dict):
            for k, v in o.items():
                walk(v, path + "/" + str(k))
        elif isinstance(o, list):
            for i, v in enumerate(o):
                walk(v, f"{path}[{i}]")
        elif isinstance(o, str):
            for pat, label in FORBIDDEN:
                if re.search(pat, o):
                    hits.append((label, path, o[:80]))
    walk(obj)
    return hits

# ---------------------------------------------------------------- main
def main():
    print("== inventory ==", flush=True)
    inv, counts = build_inventory()
    print("public repos:", counts, "total", len(inv), flush=True)
    print("== fork ahead ==", flush=True)
    ahead = fork_ahead(inv)
    orig_forks = {k: v for k, v in ahead.items() if v and v > 0}
    print("forks with original work:", orig_forks, flush=True)

    print("== ground0 / rulesets ==", flush=True)
    rc, out, err = gh("api", "repos/Foundation-0/ground0")
    ground0_exists = (rc == 0)
    rc2, out2, err2 = gh("api", "repos/Foundation-0/continuum/rulesets")
    rulesets = None
    ruleset_api = False
    if rc2 == 0:
        ruleset_api = True
        try:
            rulesets = json.loads(out2)
        except Exception:
            rulesets = []
    ruleset_names = [r.get("name") for r in (rulesets or [])] if isinstance(rulesets, list) else []
    print("ground0_exists:", ground0_exists, "ruleset_api:", ruleset_api, ruleset_names, flush=True)

    print("== HF ==", flush=True)
    hf_models, hf_err_m = hf_list("models")
    hf_datasets, hf_err_d = hf_list("datasets")
    print("hf models:", len(hf_models), "datasets:", len(hf_datasets), flush=True)

    print("== resolve entries ==", flush=True)
    entries = []
    gaps = []
    mapcache = {}
    for e in E:
        repo = e["origin_repo"]
        meta = inv.get(repo)
        if meta is None or meta.get("private") is not False:
            gaps.append(f"{e['slug']}: repo {repo} not public/in inventory - SKIPPED")
            continue
        if repo not in mapcache:
            mapcache[repo] = load_map(repo)
        rows = mapcache[repo]
        res = resolve_commit(repo, e["key_specs"], rows)
        if not res:
            gaps.append(f"{e['slug']}: no first-add commit resolved for {e['key_specs']} in {repo}")
            continue
        sha = res["sha"]
        ver = verify_commit(repo, sha)
        if not ver:
            # commit not on remote (history rewrite?) -> API fallback on first key file
            fc = None
            for s in e["key_specs"]:
                if "*" not in s and not s.endswith("/"):
                    fc = api_first_commit(repo, s)
                    if fc:
                        break
            if not fc:
                gaps.append(f"{e['slug']}: commit {sha[:10]} not verifiable on remote")
                continue
            sha = fc["sha"]; ad = fc["ad"]; cd = fc["cd"]; files = fc["files"]
        else:
            ad = ver["ad"] or res["ad"]; cd = ver["cd"] or res["cd"]; files = res["files"]
        lic = (meta.get("license") or {})
        spdx = lic.get("spdx_id") if lic else None
        if spdx in (None, "NOASSERTION"):
            spdx = None
        entry = {
            "origin_repo": repo,
            "is_private": False,
            "slug": e["slug"],
            "title": e["title"],
            "topic_folder": e["topic_folder"],
            "commit_sha": sha,
            "author_date_utc": ad,
            "committer_date_utc": cd,
            "commit_url": f"https://github.com/{repo}/commit/{sha}",
            "key_files": files,
            "pr_or_issue_number": e["pr_or_issue_number"],
            "license": spdx,
            "novelty_tier": e["novelty_tier"],
            "oracle_type": e["oracle_type"],
            "summary": e["summary"],
        }
        entries.append(entry)
        print(f"  OK {e['slug']:42s} {sha[:10]} {ad} {repo}", flush=True)

    entries.sort(key=lambda x: (x["topic_folder"], x["author_date_utc"] or "", x["slug"]))

    catalog = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "purpose": "Public provenance catalog of verified breakthroughs for the planned Foundation-0/ground0 preservation repository. Search/collection phase only; ground0 not created.",
        "ground0_exists": ground0_exists,
        "ruleset_api": {
            "available": ruleset_api,
            "checked_endpoint": "GET /repos/Foundation-0/continuum/rulesets",
            "active_rulesets": ruleset_names,
            "mutated": False,
        },
        "scope": {
            "organizations": ORGS,
            "user": USER,
            "public_repo_counts": counts,
            "public_repos_total": len(inv),
            "forks_with_original_work": orig_forks,
            "fork_policy": "Forks excluded unless ahead_by>0 vs a public parent; private parents never inspected.",
        },
        "topic_folders": FOLDERS,
        "hf_public_models": hf_models,
        "hf_public_datasets": hf_datasets,
        "entries": entries,
        "gaps_notes": gaps,
    }

    hits = leak_scan(catalog)
    if hits:
        print("!! LEAK HITS:", hits[:20], flush=True)
        raise SystemExit("leak scan failed - aborting write")
    # extra: ensure every entry repo public
    for en in entries:
        assert inv[en["origin_repo"]]["private"] is False

    cat_path = os.path.join(SCRATCH, "GROUND0_PROVENANCE_CATALOG.json")
    with open(cat_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(catalog, f, sort_keys=True, ensure_ascii=False, indent=2)
        f.write("\n")

    # summary markdown
    by_folder = {}
    for en in entries:
        by_folder.setdefault(en["topic_folder"], []).append(en)
    n1 = sum(1 for e in entries if e["novelty_tier"] == "N1")
    n2 = sum(1 for e in entries if e["novelty_tier"] == "N2")
    lines = []
    lines.append("# Ground0 Provenance Catalog — Summary")
    lines.append("")
    lines.append(f"Generated (UTC): {catalog['generated_at_utc']}")
    lines.append("")
    lines.append(f"- Public repos scanned: **{len(inv)}** " + ", ".join(f"{k}={v}" for k, v in counts.items()))
    lines.append(f"- Discoveries extracted: **{len(entries)}** (N1={n1}, N2={n2})")
    lines.append(f"- Topic folders used: **{len(by_folder)}/{len(FOLDERS)}**")
    lines.append(f"- Public HF models: **{len(hf_models)}**, datasets: **{len(hf_datasets)}** (namespace `{USER}`)")
    lines.append(f"- `Foundation-0/ground0` exists: **{str(ground0_exists).lower()}** (not created)")
    lines.append(f"- Ruleset API available: **{str(ruleset_api).lower()}** (`GET continuum/rulesets`; active: {', '.join(ruleset_names) or 'none'})")
    lines.append("")
    lines.append("## Entries by topic folder")
    for folder in FOLDERS:
        ents = by_folder.get(folder, [])
        lines.append("")
        lines.append(f"### {folder}  ({len(ents)} entries)")
        if not ents:
            lines.append("")
            lines.append("_No entries — see gaps/notes._")
            continue
        lines.append("")
        lines.append("| Slug | Title | Origin repo | First publish (UTC) | Tier | Oracle | PR/Issue |")
        lines.append("|---|---|---|---|---|---|---|")
        for en in ents:
            pr = en["pr_or_issue_number"]
            prs = f"#{pr}" if pr else "—"
            lines.append(f"| `{en['slug']}` | {en['title']} | `{en['origin_repo']}` | {en['author_date_utc']} | {en['novelty_tier']} | {en['oracle_type']} | {prs} |")
    lines.append("")
    lines.append("## Public Hugging Face artifacts")
    lines.append("")
    lines.append(f"### Models ({len(hf_models)})")
    lines.append("")
    for m in hf_models:
        lines.append(f"- `{m['id']}`" + (f" ({m['pipeline_tag']})" if m.get("pipeline_tag") else ""))
    lines.append("")
    lines.append(f"### Datasets ({len(hf_datasets)})")
    lines.append("")
    for d in hf_datasets:
        lines.append(f"- `{d['id']}`")
    lines.append("")
    lines.append("## Gaps / notes")
    lines.append("")
    if gaps:
        for g in gaps:
            lines.append(f"- {g}")
    else:
        lines.append("- All curated discoveries resolved and verified.")
    lines.append("- Forks with original work cataloged: `Foundation-0/virtual-human`, `Moissanite-Labs/warp-drive`. Other ahead-forks (`TamaHermes`, `exoplanets`, `hermes-agent`, `human-atlas`) carry no verified scientific breakthrough; ahead=0 research mirrors (integer-mult-bounds, integer-factoring, quasi-rh-hillclimb, yang-mills, mobius-x1, gf2m-circuits, erdos-875, conway-99, cereproof) excluded per public-only/original-work policy.")
    lines.append("- Remaining Proven-Commons packages (http, json, codec, semver, pep440, png, mqtt, etc.) are covered collectively by the `proven-commons-anthology` audit entry; utf8 and rfc3339 flagged individually.")
    lines.append("- Scanned repos with no verified breakthrough yet (scaffold/early-stage or app-only): hawking, quantum, astr0, gaia-dr4, lost-eclipses, plate-novae, wwssn-microseisms, st0a, rism-anon, cosmic-denoising, discussi0n, plate-eclipses, silic0n, physics0, certified-orbits, covering-min-modulus, relative-equilibria, formal-claims-audit, thermal-capture, ductricity, aletheion, nullmodem, Moissanite exo*/ml-os/scry/synmerit/heedle/tokenpage/MDE/ethos/weft-eido/weft-corpus, aska funi-*/cfrp-*/dock/graph-fab, ahrazzle apps. aska structural kits (funi-floors, cfrp-truss, cfrp-masts, funi-frame, cfrp-strengthening) carry engineering certificates but are not cataloged as scientific breakthroughs.")
    lines.append("- `open-math-agents` fork compare re-checked this run; see scope.forks_with_original_work.")
    lines.append("- All commit SHAs verified present on the public remote; dates normalized to UTC. Licenses are GitHub SPDX IDs (null where GitHub reports none).")
    lines.append("")
    sum_path = os.path.join(SCRATCH, "GROUND0_CATALOG_SUMMARY.md")
    with open(sum_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines))

    def sha256(p):
        return hashlib.sha256(open(p, "rb").read()).hexdigest()
    cat_hash = sha256(cat_path)
    sum_hash = sha256(sum_path)

    receipt = [
        "# EXT_GROUND0_SCOUT_RECEIPT",
        f"public_repos_scanned: {len(inv)} (" + ", ".join(f"{k}={v}" for k, v in counts.items()) + ")",
        f"forks_with_original_work: {len(orig_forks)} (cataloged: virtual-human, warp-drive)",
        f"discoveries_extracted: {len(entries)} (N1={n1}, N2={n2})",
        f"topic_folders_used: {len(by_folder)}/{len(FOLDERS)}",
        f"hf_public_models: {len(hf_models)}; hf_public_datasets: {len(hf_datasets)}",
        f"ground0_exists: {str(ground0_exists).lower()}",
        f"ruleset_api: {'available' if ruleset_api else 'unavailable'} (GET continuum/rulesets; active: {', '.join(ruleset_names) or 'none'}; mutated=false)",
        f"catalog_sha256: {cat_hash}",
        f"summary_sha256: {sum_hash}",
        f"leak_scan: PASS (0 private repos, 0 internal IDs, 0 home paths, 0 secrets); gaps: {len(gaps)}",
    ]
    rec_path = os.path.join(SCRATCH, "EXT_GROUND0_SCOUT_RECEIPT.md")
    with open(rec_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(receipt) + "\n")

    # append ONE 3-line queue entry (idempotent)
    qpath = os.path.join(PROJ, "cartography", "EXPERIMENTATION_QUEUE.md")
    qtxt = open(qpath, encoding="utf-8").read()
    if "Foundation-0/ground0" not in qtxt:
        block = (
            "\n## Foundation-0/ground0 — public provenance catalog (2026-12-01)\n"
            f"- Scanned {len(inv)} public repos across 5 orgs + {USER}; extracted {len(entries)} verified discoveries (N1={n1}, N2={n2}) into `scratch/GROUND0_PROVENANCE_CATALOG.json` across {len(by_folder)} topic folders.\n"
            f"- `ground0_exists=false`; ruleset API available on `Foundation-0/continuum` (active: {', '.join(ruleset_names) or 'none'}). Next phase: create repo + `preserve/ground0/<slug>` imports (not done here).\n"
        )
        with open(qpath, "a", encoding="utf-8", newline="\n") as f:
            f.write(block)
        print("queue entry appended", flush=True)
    else:
        print("queue entry already present - skipped", flush=True)

    print("\n== DONE ==", flush=True)
    print("entries:", len(entries), "gaps:", len(gaps), flush=True)
    print("catalog:", cat_path, flush=True)
    print("summary:", sum_path, flush=True)
    print("receipt:", rec_path, flush=True)
    print("catalog_sha256:", cat_hash, flush=True)
    print("summary_sha256:", sum_hash, flush=True)
    if gaps:
        print("GAPS:", flush=True)
        for g in gaps:
            print("  -", g, flush=True)

if __name__ == "__main__":
    main()
