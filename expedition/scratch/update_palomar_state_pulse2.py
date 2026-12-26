import json
from datetime import datetime, timezone

STATE_PATH = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/palomar_portal_state.json"
DIFF_PATH = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_live_diff.json"

with open(STATE_PATH, "r", encoding="utf-8") as f:
    state = json.load(f)

with open(DIFF_PATH, "r", encoding="utf-8") as f:
    diff = json.load(f)

now_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
state["last_checked_utc"] = now_utc
state["last_run_utc"] = now_utc
state["last_pulse_iteration"] = 2
state["next_portal_number"] = 679

snap = state["registry_snapshot"]
snap["revision"] = diff["live_meta"]["revision"]
snap["release_sha256"] = diff["live_meta"]["release"]
snap["totals"] = {
    "results": diff["live_meta"]["totals"]["results"],
    "projects": diff["live_meta"]["totals"]["projects"],
    "versions": diff["browse_meta"]["versions"],
    "active_days": diff["browse_meta"]["years"][0]["days"],
}

new_portals = {
    "Portal 674": {
        "cert_id": "PALOMAR-2026-12-15-000030",
        "version": 1,
        "portal": 674,
        "title": "Formal Lean 4 Upper Bounds for Binary Quantum Stabilizer Codes (1,355 Tightened Entries on Grassl's Table, n <= 256)",
        "repository": "RoaminS/qec-grassl-bounds-lean4",
        "commit": "011aa0778bb444503a7cadd9dd1deb3c8070630f",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.36.0",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["quant-ph", "cs.IT", "math.CO"],
        "msc2020": ["81P70", "94B65"],
        "k11b_receipt": "scratch/portal_receipts/RoaminS__qec-grassl-bounds-lean4.json",
        "k11b_receipt_sha256": "6151441d8d1a130e728de813b9fd671273de9c9440138febae3a65951ab89cad",
        "sop9_non_default_branches": 0,
        "sop9_open_prs": 0,
        "sop10_author_repos": 30,
        "pillars_hit": 0,
        "top_pillars": [],
        "rag_top3": [
            "Coding theory verification \u00b7 2026-12-11",
            "Foundation-0/gfq-codes",
            "Frontier 4 \u00b7 12 December 2026",
        ],
        "interpose_sha256": "2916d07f6a61b7b081e3f339ba61d324680d302e2c4d9f0de515cd095f1eb1f6",
        "gauge_diff_pair": "P660 (zblore D>=1 qudit MacWilliams) + P673 (QEDist) + Foundation-0/gfq-codes + math0#107/#111 + ground0#50 <-> binary D=2 MacWilliams & Rains shadow LP upper bounds (1,355 entries n<=256); leaves Pure-Init Lean 4.36 GF(q)/qudit Rains LP (D>=3) & asymmetric CSS open for outbound Palomar",
        "sop28_orthogonal": True,
        "novelty": "N1",
        "status": "ingested",
    },
    "Portal 675": {
        "cert_id": "PALOMAR-2026-12-15-000037",
        "version": 1,
        "portal": 675,
        "title": "Sharp concentration tails for weakly reversible stochastic reaction networks",
        "repository": "lixiviant-ai/palomar-sharp-concentration-tails",
        "commit": "4d4b78e3220b26dd69dc0943aed19352ddbfd68f",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.35.0",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["math.PR", "q-bio.MN"],
        "msc2020": ["60J27", "60J85", "60F10"],
        "k11b_receipt": "scratch/portal_receipts/lixiviant-ai__palomar-sharp-concentration-tails.json",
        "k11b_receipt_sha256": "2a74fd4ba4ab398ee8ca537605c79ae690896594aff1a5e05d792b3dfc88f19f",
        "sop9_non_default_branches": 0,
        "sop9_open_prs": 0,
        "sop10_author_repos": 16,
        "pillars_hit": 2,
        "top_pillars": ["optimization_quantization(1)", "pure_math_formal(1)"],
        "rag_top3": [
            "Markov concentration certificates",
            "ASTRA W3G \u00b7 LPI-28 \u00b7 11 Dec 2026",
            "Foundation-0/cave-expedition",
        ],
        "interpose_sha256": "2916d07f6a61b7b081e3f339ba61d324680d302e2c4d9f0de515cd095f1eb1f6",
        "gauge_diff_pair": "LPI-15 (EXP-CAUSAL-CURRENTS-CONTINUUM-CONVERGENCE) + Foundation-0/bi0 + lean-stochastic-thermodynamics <-> Poisson-scale (1+H)exp(-(1-zeta)VR log R) tail bounds & balanced birth-death cut enclosures (enclosure_upper/lower); contrasts weakly reversible containment with driven-NESS TUR irreversibility & opens Pure-Init Lean 4.36 Kirchhoff/birth-death enclosure target",
        "sop28_orthogonal": True,
        "novelty": "N2",
        "status": "ingested",
    },
    "Portal 676": {
        "cert_id": "PALOMAR-2026-12-15-000019",
        "version": 1,
        "portal": 676,
        "title": "A Proof of the Krzyz conjecture's coefficient bound",
        "repository": "ianchan16384-ship-it/PalomarLeanKrzyz",
        "commit": "cd345941d63d4312d616b00408f2f27e4dca1641",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.35.0-rc2",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["math.CV"],
        "msc2020": ["30C50", "30H05"],
        "k11b_receipt": "scratch/portal_receipts/ianchan16384-ship-it__PalomarLeanKrzyz.json",
        "k11b_receipt_sha256": "f84ea0227dd18e75e24a8108a205b63076b23bd0f924713848badbd16cafb055",
        "sop9_non_default_branches": 3,
        "sop9_open_prs": 3,
        "sop10_author_repos": 2,
        "pillars_hit": 1,
        "top_pillars": ["optimization_quantization(1)"],
        "rag_top3": [
            "Portal 622 \u2014 `Mira-Cult/math`: All-Orders Krzy\u017c Conjecture Lean `4.35.0` Proof, Exact $\\mathbb{Q}(\\sqrt{7})$ 1",
            "Portal 655 \u2014 *Counterexamples and Holomorphic No-Go Rigidity for the Euclidean, Hyperbolic, and Symplectic Ati",
            "Portal 658 \u2014 *Logarithmic bounds for bounded-torsion Freiman\u2013Ruzsa, ternary covering and $U^3$ inversion* (`PA",
        ],
        "interpose_sha256": "2916d07f6a61b7b081e3f339ba61d324680d302e2c4d9f0de515cd095f1eb1f6",
        "gauge_diff_pair": "Foundation-0/incentre-lattices#123 (Krzyz Abel min_residual=7859829047010) + P622 (Mira-Cult/math) <-> all-orders Krzyz |a_n| <= 2/e coefficient bound, equality characterization, & strict-modulus extremizer (supersedes Wave-2 reserve 2026-12-03-000074 <0.85084); leaves Pure-Init finite-truncation / Abel-residual Krzyz sub-cases for outbound Palomar",
        "sop28_orthogonal": True,
        "novelty": "N0",
        "status": "ingested",
    },
    "Portal 677": {
        "cert_id": "PALOMAR-2026-12-15-000017",
        "version": 1,
        "portal": 677,
        "title": "Maximum perimeter and uniqueness for convex equilateral 16-gons of diameter at most one",
        "repository": "Wangzhonghan311/reinhardt16",
        "commit": "b266c214d0c84503b48bfdc7e21aa1806871123c",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.37.0-rc2",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["math.MG", "math.OC"],
        "msc2020": ["52A40", "52A10", "52B60"],
        "k11b_receipt": "scratch/portal_receipts/Wangzhonghan311__reinhardt16.json",
        "k11b_receipt_sha256": "d220bc93fe6c99c5165ace8b7aa7da37a191f2bbda09300d5d43ff184688fafe",
        "sop9_non_default_branches": 3,
        "sop9_open_prs": 0,
        "sop10_author_repos": 8,
        "pillars_hit": 0,
        "top_pillars": [],
        "rag_top3": [
            "AUDIT-114: Cross-Org Exact-Operator Unification (`zone-canon-v0`, Exact-$\\mathbb{Q}$ Sylvester Inertia, and Ty",
            "AUDIT-118B \u2014 Meta-Recursive Content Torus-Knot Weaving & Missed-Discovery Mining (`Track S19b`)",
            "Track S146 (`EXP-Q36a`, `PREREG-W19` Phase II): 2-Stage Hybrid Local RAG Graph + Cheap Local Embedding Engine ",
        ],
        "interpose_sha256": "2916d07f6a61b7b081e3f339ba61d324680d302e2c4d9f0de515cd095f1eb1f6",
        "gauge_diff_pair": "P663 (mgpai22/math odd-k hulls) + Foundation-0/incentre-lattices + ground0 <-> equilateral diameter<=1 16-gon unique Bingane-Audet maximizer 16*sqrt(2-2c) via degree-12 root c in (0.9808,0.9809), difference-body inward deficit, & 10^-90 enclosure; opens Pure-Init Lean 4.36 Sturm/interval root isolation & small-n (n=6..14) polygon perimeter bounds",
        "sop28_orthogonal": True,
        "novelty": "N1",
        "status": "ingested",
    },
    "Portal 678": {
        "cert_id": "PALOMAR-2026-12-15-000034",
        "version": 1,
        "portal": 678,
        "title": "An Ideal Arithmetic Spectrometer for the Riemann Zeta Function: Exact Inversion, Stable Reconstruction and Spectral Completeness",
        "repository": "alexodas/TruncatedSieveFlux",
        "commit": "6ec5faeb74beff154b37697b89f002b81fa2eb19",
        "license": "Apache-2.0",
        "trust_level": "high",
        "lean_toolchain": "leanprover/lean4:v4.35.0-rc2",
        "kernels": ["con-ron", "nanoda"],
        "arxiv": ["math.NT", "math.LO"],
        "msc2020": ["11M06", "11M26", "11N37", "03B35"],
        "k11b_receipt": "scratch/portal_receipts/alexodas__TruncatedSieveFlux.json",
        "k11b_receipt_sha256": "b7e9c35923aeebadae51e6560a0a0be8e36fadfb3722422c9c5082b22dcba7a1",
        "sop9_non_default_branches": 0,
        "sop9_open_prs": 0,
        "sop10_author_repos": 5,
        "pillars_hit": 3,
        "top_pillars": [
            "architecture_silicon(2)",
            "pure_math_formal(2)",
            "optimization_quantization(1)",
        ],
        "rag_top3": [
            "math0 #75 B2 \u00b7 sharp four-vertex graph response \u00b7 11 Dec 2026",
            "Graphene exact certificates \u00b7 11 December 2026",
            "Foundation-0/cave-expedition",
        ],
        "interpose_sha256": "2916d07f6a61b7b081e3f339ba61d324680d302e2c4d9f0de515cd095f1eb1f6",
        "gauge_diff_pair": "Foundation-0/math0 + verge + Moissanite-Labs/siliquant <-> exact GCD covariance kernel (gcd(i,j)^2-1)/(12*i*j), universal Bertrand lower bound |W(2k,R)| >= 1/L(R), & greedy rational diagonal decoder rationalDecode; direct Pure-Init Lean 4.36 outbound Palomar target for finite arithmetic noncancellation W(2k,R)!=0 & finite rational diagonal decoding",
        "sop28_orthogonal": False,
        "novelty": "N2",
        "status": "ingested",
    },
}

state["ingested_portals"].update(new_portals)

wave2_add = {
    "PALOMAR-2026-12-15-000032": {
        "repo": "lixiviant-ai/palomar-spatial-global-attractor",
        "reason": "Boundary barrier for conservative complex-balanced reaction-diffusion systems (K-12 math.AP/math.DS, pairs w/ P675 & Foundation-0/bi0/continuum)",
    },
    "PALOMAR-2026-12-15-000035": {
        "repo": "lixiviant-ai/palomar-one-dollo",
        "reason": "Poly-time recognition/reconstruction of unrestricted 1-Dollo phylogenies (K-12 q-bio.PE/cs.DS, pairs w/ Foundation-0/bi0)",
    },
    "PALOMAR-2026-12-15-000028": {
        "repo": "a-balitskiy/Bang-s-conjecture-Lean-verification",
        "reason": "Bang's affine plank conjecture by integration (SOP-28 math.MG, pairs w/ P677 & incentre-lattices)",
    },
    "PALOMAR-2026-12-15-000014": {
        "repo": "Toolbloxindex/solved-problems",
        "reason": "Quantitative Sendov critical-gap bounds & single-arc dual barrier (math.CV, pairs w/ P676 & Mira-Cult/math)",
    },
}
state["wave2_reserve"]["PALOMAR-2026-12-03-000074"]["reason"] = (
    "Uniform bound <85084/100000 for Krzyz conjecture (superseded on full 2/e bound by P676 PALOMAR-2026-12-15-000019)"
)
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

with open(STATE_PATH, "w", encoding="utf-8") as f:
    json.dump(state, f, indent=2)
    f.write("\n")

print(
    f"Updated {STATE_PATH} at {now_utc}: rev={snap['revision']}, "
    f"counts={state['counts']}, next_portal={state['next_portal_number']}"
)
