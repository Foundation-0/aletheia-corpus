import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

STATE_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/palomar_portal_state.json")
DIFF_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json")
INTER_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_palomar_inbound3_dec16.json")
RECEIPT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_receipts")

state = json.loads(STATE_PATH.read_text(encoding="utf-8"))
diff = json.loads(DIFF_PATH.read_text(encoding="utf-8"))
inter_bytes = INTER_PATH.read_bytes()
inter_sha = hashlib.sha256(inter_bytes).hexdigest()
inter_list = json.loads(inter_bytes.decode("utf-8"))
inter_by_cid = {item["cert_id"]: item["interpose"] for item in inter_list}


def load_receipt_sha(filename: str) -> str:
    d = json.loads((RECEIPT_DIR / filename).read_text(encoding="utf-8"))
    return d["receipt_sha256"]


def extract_interpose_summary(cid: str):
    res = inter_by_cid[cid]
    pm = [p for p in res["pillar_matrix"] if p.get("hit")]
    pm.sort(key=lambda p: (-int(p.get("score", 0)), p["pillar"]))
    top_pillars = [f"{p['pillar']}({p.get('score', 0)})" for p in pm]
    rag_top3 = [h["title"] for h in res.get("rag_hits", [])[:3]]
    return res["pillars_hit"], top_pillars, rag_top3


now_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
state["last_checked_utc"] = now_utc
state["last_run_utc"] = now_utc
state["last_pulse_iteration"] = 3
state["next_portal_number"] = 689

snap = state["registry_snapshot"]
snap["revision"] = diff["live_meta"]["revision"]
snap["release_sha256"] = diff["live_meta"]["release"]
snap["totals"] = {
    "results": diff["live_meta"]["totals"]["results"],
    "projects": diff["live_meta"]["totals"]["projects"],
    "versions": diff["browse_meta"]["versions"],
    "active_days": diff["browse_meta"]["years"][0]["days"],
}
snap["date_range_utc"] = ["2026-08-08", "2026-12-16"]

specs = [
    {
        "portal": 684,
        "cert_id": "PALOMAR-2026-12-15-000065",
        "version": 1,
        "title": "Quantum capacity of the symmetric platypus channel",
        "repository": "jjtripodo-lgtm/symmetric-platypus-capacity",
        "commit": "5e178f30fb0230a940126a55aa6fecf6eb27f17a",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.35.0-rc2",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["quant-ph", "math.IT"],
        "msc2020": ["81P45", "94A17", "03B35"],
        "receipt_file": "jjtripodo-lgtm__symmetric-platypus-capacity.json",
        "sop9_non_default_branches": 1,
        "sop9_open_prs": 0,
        "sop10_author_repos": 28,
        "gauge_diff_pair": (
            "Foundation-0/gfq-codes + P674 + P660 <-> additive block coherent information "
            "m*log2(phi) for symmetric 3->3x2 Stinespring isometry V via Q(sqrt(5)) golden-ratio "
            "stationarity p*=(3-sqrt(5))/2; opens Pure-Init Lean 4.36 Fin 3 Kraus Gram V^dagger V = I_3 "
            "& exact Q(sqrt(5)) polynomial stationarity slice for outbound Palomar"
        ),
        "sop28_orthogonal": True,
        "novelty": "N1",
    },
    {
        "portal": 685,
        "cert_id": "PALOMAR-2026-12-15-000046",
        "version": 1,
        "title": "Linear neutrality tests for allele counts sampled at two times: completeness, signs under selection, and robustness",
        "repository": "cenozoic-works/rhone-theory",
        "challenge_path": "Palomar/TwoTimeWFSelectionCompleteness/Challenge.lean",
        "commit": "d99f66a730569e5b693eb6bc59b58a5e66da2978",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.35.0-rc3",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["q-bio.PE", "math.ST", "math.PR"],
        "msc2020": ["92D10", "62F03", "60J10", "41A10"],
        "receipt_file": "cenozoic-works__rhone-theory.json",
        "sop9_non_default_branches": 0,
        "sop9_open_prs": 0,
        "sop10_author_repos": 3,
        "gauge_diff_pair": (
            "Foundation-0/bi0 + P675 (lixiviant-ai) + LPI-15 <-> two-time Wright-Fisher martingale-difference "
            "linear basis T_i (2<=i<=n1), folded n1<=3 impossibility vs n1=4 kernel 12*sum w x(1-x)(1-2x)(x-y), "
            "& exact 2*F*sum w x(1-x) inbreeding shift; top Pure-Init Lean 4.36 Q-polynomial target for bi0/Palomar"
        ),
        "sop28_orthogonal": True,
        "novelty": "N2",
    },
    {
        "portal": 686,
        "cert_id": "PALOMAR-2026-12-15-000049",
        "version": 1,
        "title": "Composite-modulus divisibility of half-order even-power additive permanents (OEIS A278847)",
        "repository": "lflowers01/oeis-a278847",
        "commit": "6951658a72039727ca5f383a3024914ee3663bb9",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["math.NT", "math.CO"],
        "msc2020": ["11C20", "15A15", "05A19", "11A07"],
        "receipt_file": "lflowers01__oeis-a278847.json",
        "sop9_non_default_branches": 0,
        "sop9_open_prs": 0,
        "sop10_author_repos": 30,
        "gauge_diff_pair": (
            "Foundation-0/math0#129 (binomialStirling/primeCollapse) + math0#96 (Dittert permanent) + "
            "P647 (lflowers01/oeis-a355350) <-> commutative-ring additive permanent sum k!(n-k)! e_k(x) e_{n-k}(y) "
            "& half-block Frobenius factorization mod p; leaves open mod p^2 half-order supercongruences & "
            "d-weighted prime residue a_{r,d}(n) mod p for Pure-Init Lean 4.36 math0/Palomar"
        ),
        "sop28_orthogonal": False,
        "novelty": "N2",
    },
    {
        "portal": 687,
        "cert_id": "PALOMAR-2026-12-15-000054",
        "version": 1,
        "title": "Real-Rootedness and Strict Consecutive Interlacing for Pattern-Avoiding Big-Descent Polynomials",
        "repository": "kpcpark/big-descents-real-rooted",
        "commit": "4a02a18a8e589661bcdbe230c2c47b7283bbd1bd",
        "license": "MIT",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["math.CO", "math.CV", "math.CA"],
        "msc2020": ["05A05", "05A15", "26C10", "30C15"],
        "receipt_file": "kpcpark__big-descents-real-rooted.json",
        "sop9_non_default_branches": 1,
        "sop9_open_prs": 0,
        "sop10_author_repos": 26,
        "gauge_diff_pair": (
            "Foundation-0/math0 + incentre-lattices + continuum <-> [ERZ26] Conj 4.4 real-rootedness & "
            "strict interlacing for {132}/{213} and {231,321}/{312,321} via 2,223 pure-Nat alternating brackets, "
            "13 pure-Int FerrariZBox certs (S=4096), & depressed-cubic Bernstein witness [13,283,267,88,10]; "
            "opens open [ERZ26] Conj 4.6 log-concavity of B_n(t; 123,132) & Pure-Init finite bracket/Bernstein engine"
        ),
        "sop28_orthogonal": True,
        "novelty": "N2",
    },
    {
        "portal": 688,
        "cert_id": "PALOMAR-2026-12-15-000068",
        "version": 1,
        "title": "Unconditional Upper Bound C_95 <= 19999/16000 for the Ring Loading Constant",
        "repository": "Civitasmass/ring-loading-19999-16000",
        "commit": "0e56915bec39fc3b897e75741e1ed1579b70dfee",
        "license": "MIT",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["math.CO", "cs.DM", "math.OC"],
        "msc2020": ["90C27", "68R10", "05C38", "68W25"],
        "receipt_file": "Civitasmass__ring-loading-19999-16000.json",
        "sop9_non_default_branches": 0,
        "sop9_open_prs": 0,
        "sop10_author_repos": 10,
        "gauge_diff_pair": (
            "Foundation-0/quotient-lp-bounds + P664 (gnrs-edge-sums/hadamard-sparse-cut) + P672 (l1^d cuts) <-> "
            "1D signed prefix-suffix cut discrepancy |sum_{i<k} z_i - sum_{i>=k} z_i| <= 19999/16000 (z_i in {v_i, -u_i}) "
            "via 1/16000 discrete mesh & odd-cycle M=3997 descent conservation; opens Pure-Init Lean 4.36 "
            "Schrijver-Seymour-Winkler uncrossing reduction (explicitly unformalized) + rational 1/16000 cut verifier"
        ),
        "sop28_orthogonal": True,
        "novelty": "N2",
    },
]

new_portals = {}
for s in specs:
    pillars_hit, top_pillars, rag_top3 = extract_interpose_summary(s["cert_id"])
    key = f"Portal {s['portal']}"
    entry = {
        "cert_id": s["cert_id"],
        "version": s["version"],
        "portal": s["portal"],
        "title": s["title"],
        "repository": s["repository"],
        "commit": s["commit"],
        "license": s["license"],
        "trust_level": s["trust_level"],
        "lean_toolchain": s["lean_toolchain"],
        "kernels": s["kernels"],
        "arxiv": s["arxiv"],
        "msc2020": s["msc2020"],
        "k11b_receipt": f"scratch/portal_receipts/{s['receipt_file']}",
        "k11b_receipt_sha256": load_receipt_sha(s["receipt_file"]),
        "sop9_non_default_branches": s["sop9_non_default_branches"],
        "sop9_open_prs": s["sop9_open_prs"],
        "sop10_author_repos": s["sop10_author_repos"],
        "pillars_hit": pillars_hit,
        "top_pillars": top_pillars,
        "rag_top3": rag_top3,
        "interpose_sha256": inter_sha,
        "gauge_diff_pair": s["gauge_diff_pair"],
        "sop28_orthogonal": s["sop28_orthogonal"],
        "novelty": s["novelty"],
        "status": "ingested",
    }
    if "challenge_path" in s:
        entry["challenge_path"] = s["challenge_path"]
    new_portals[key] = entry

state["ingested_portals"].update(new_portals)

wave2_add = {
    "PALOMAR-2026-12-15-000069": {
        "repo": "cheolminkimresearch86/half-lattice-rigidity",
        "reason": "Sine process, zeta zero stability & computable dyadic rational tensor probes (math.NT/math.PR, 2-pt pair w/ P678 TruncatedSieveFlux & math0)",
    },
    "PALOMAR-2026-12-16-000004": {
        "repo": "QuanyuTang/planar-neumann-dirichlet-comparison-palomar",
        "reason": "Strict planar Neumann-Dirichlet eigenvalue shift (K-12 math.SP/math.AP, pairs w/ Foundation-0/continuum & spectral-inertia)",
    },
    "PALOMAR-2026-12-16-000002": {
        "repo": "math-optimization-problems/c3a-ghr-constant",
        "reason": "C_3a <= 4687684450769913/3593842235630380 cap-set/GHR bound (LICENSE_WARNING: CC-BY-NC-SA-4.0 — watch-only/clean-room math only, pairs w/ Civitasmass/capset & gfq-codes)",
    },
    "PALOMAR-2026-12-15-000063": {
        "repo": "skyho0526/perfect-mondrian-partition",
        "reason": "n=42 perfect Mondrian partition of side 1366041600 (K-12 math.CO/math.MG, pairs w/ incentre-lattices & mgpai22 square packing)",
    },
    "PALOMAR-2026-12-16-000001": {
        "repo": "MColbrook/cantor-spectrum-lean",
        "reason": "Cantor spectrum near bottom for Bohr almost-periodic Schrodinger (qualified trust, math.SP/math.CA, pairs w/ P657 & continuum)",
    },
}
state["wave2_reserve"].update(wave2_add)

ingested_ids = {v["cert_id"] for v in new_portals.values()}
wave2_ids = set(wave2_add.keys())

seen = state["seen_cert_ids"]
for c in diff["new_certs"]:
    cid = c["id"]
    if cid in ingested_ids:
        st = "ingested"
    elif cid in wave2_ids:
        st = "queued_wave2"
    else:
        st = "cataloged"
    seen[cid] = {
        "v": c["version"],
        "pub": c["published_at"][:10],
        "repo": c["source"]["repository"],
        "trust": c["trust"]["level"],
        "status": st,
    }

for item in diff["updated_versions"]:
    c = item["entry"]
    cid = c["id"]
    prev_st = seen.get(cid, {}).get("status", "cataloged")
    seen[cid] = {
        "v": c["version"],
        "pub": c["published_at"][:10],
        "repo": c["source"]["repository"],
        "trust": c["trust"]["level"],
        "status": prev_st,
    }

ing_total = sum(1 for v in seen.values() if v.get("status") == "ingested")
w2_total = sum(1 for v in seen.values() if v.get("status") == "queued_wave2")
cat_total = sum(1 for v in seen.values() if v.get("status") == "cataloged")
other_total = len(seen) - ing_total - w2_total - cat_total
if other_total != 0:
    raise ValueError(f"Unexpected statuses count={other_total}")

state["counts"] = {
    "total_tracked_cert_ids": len(seen),
    "ingested_this_run": len(new_portals),
    "ingested_cert_ids_total": ing_total,
    "queued_wave2": w2_total,
    "cataloged_baseline": cat_total,
}

STATE_PATH.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
print(
    f"Updated {STATE_PATH} at {now_utc}: rev={snap['revision']}, "
    f"counts={state['counts']}, next_portal={state['next_portal_number']}"
)
