import json, hashlib
from pathlib import Path
WD = Path(".")
items = json.load(open("RECENT_MATH_SOLVES_INVENTORY.json"))
p0 = [i for i in items if i["tier"]=="P0"]
p1 = [i for i in items if i["tier"]=="P1"]
p2 = [i for i in items if i["tier"]=="P2"]
collisions = [i for i in items if "ACTIVE TARGET" in i["erdos_collision"]]
unverified = [i for i in items if "UNVERIFIED" in i["status_tag"]]
gh = [i for i in items if i["source"]=="github"]

def row(i):
    return f"| `{i['id']}` | {i['source']} | {i['date']} | {i['title'][:70]} | {i['status_tag']} | {i['erdos_collision'] or '—'} |"

md = []
md.append("# LPI-298 Recent Math Solves Sweep — Final Report (Pass 3)\n")
md.append("**Compiled:** 2026-12-22 UTC, strictly from local harvest files (ZERO web fetches). Sources: `synth_out.txt` (48 strong-match arXiv solves from 994 unique recent papers), `sweep2_out.txt` (GitHub/erdosproblems.ai/erdosproblems.com/Tao/formal-conjectures/Palomar), `PASS1_HARVEST_SUMMARY.txt`, deduped against `cartography/frontier_portals.md` + `raw2/dedup_baseline.json` (299 URLs / 116 arXiv / 127 repos / 399 Erdos numbers already portalled).\n")
md.append("## Executive Summary\n")
md.append(f"- **{len(items)} genuinely NEW unportalled solves** inventory: **{len(p0)} P0**, **{len(p1)} P1**, **{len(p2)} P2** (tracked/unverified).")
md.append(f"- **{len(collisions)} collisions with the 14 active Erdos targets**: #616 (partial Lean results, Javilop) and #642 (claimed DISPROOF by Xiaolin Wang, arXiv:2612.28629 + Lean repo dumbjack/erdos-642-lean — UNVERIFIED, needs screen).")
md.append("- Cross-checked as already portalled (excluded): `1337isnot1337/solved-conjectures` (LPI-297), `lsernau/abc-lean`, `lsernau/grh-lean` (flagged DUP in Pass 2 baseline).")
md.append("- Headline: a Dec 2026 wave of AI-formalized conjecture solves (Lean 4) plus strong arXiv preprint solves — Vojta height/GCD (x2), Kalai 3^d certified, Borodin-Kostochka, Erdos #550, Erdos-Nesetril deg-4 + large-Delta, fractal uncertainty principle, Frankl k-Sperner, Lev, Bollobas-Leader, Graver, Iitaka, Rognes counterexample, big-line-big-clique Lean proof, Nagata Lean formalization, and a claimed ETH refutation (OpenAI/Anthropic, via Quanta Dec 21).\n")
md.append("## Collision Check vs 14 Active Erdos Targets\n")
md.append("Active targets: #49, #147, #223, #308, #361, #465, #478, #579, #616, #642, #724, #908, #1060, #1094.\n")
md.append("| Item | Target | Detail | Status |")
md.append("|---|---|---|---|")
md.append("| `Javilop/erdos-616-local-transversals` | **#616** | Partial results: transversal bound + dense-core theorem with Lean proof for finite families | LEAN_FORMALIZATION (partial) |")
md.append("| `2612.28629` (Xiaolin Wang, JSP-000522) | **#642** | Claimed DISPROOF of #642 | UNVERIFIED_CLAIM/NEEDS_SCREEN |")
md.append("| `dumbjack/erdos-642-lean` | **#642** | Lean formalization of the #642 disproof claim | UNVERIFIED_CLAIM/NEEDS_SCREEN |")
md.append("\nNo collisions against #49, #147, #223, #308, #361, #465, #478, #579, #724, #908, #1060, #1094.\n")
md.append("## Top P0 Table (Immediate Frontier Math / Direct Pillar Convergence)\n")
md.append("| ID | Source | Date | Title | Status | Erdos |")
md.append("|---|---|---|---|---|---|")
for i in p0: md.append(row(i))
md.append("\n## P1 Table (High-Signal Secondary Solves & Counterexamples)\n")
md.append("| ID | Source | Date | Title | Status | Erdos |")
md.append("|---|---|---|---|---|---|")
for i in p1: md.append(row(i))
md.append(f"\n## GitHub/Lean/Formalized Solves Delta\n")
md.append(f"{len(gh)} new unportalled GitHub repos (Lean 4 formalizations, solved-conjectures aggregates, Erdos problem campaigns). Notable: `methuku-git-hub/erdos-nesetril-lean` (pairs with arXiv 2612.29989/2612.33441), `n33levo/big-line-big-clique-lean` (Neel Sarkar), `theckl/NagataConjecture` (OpenAI Nagata proof), `ProjectThreefold/es34-independent-build` (independent replay of Erdos-Straus 3/4 exponent), teorth/erdosproblems formalization delta (PRs 778-791: Lean formalizations recorded for #320, #708, #833, #916, #1012, #1152, #1198, #800). High-volume low-trust campaigns tracked at P2: `0thernes/erdos-142-battlespace-campaign-v64/v65`.\n")
md.append("## Caution / Unverified Preprints (Law 4 — never treat as proven)\n")
md.append("| ID | Claim | Tag |")
md.append("|---|---|---|")
for i in unverified: md.append(f"| `{i['id']}` | {i['title'][:80]} | {i['status_tag']} |")
md.append("\nNotably: Twin Prime claimed proof `2612.25640` (crackpot-pattern), claimed Artin holomorphy/extended RH proofs `2612.28560`, claimed topological Poincare Lean proof `SpicyTrading/poincare-core` (498 files), claimed ABC/GRH Lean proofs (`lsernau`, already DUP-flagged), claimed Bost conjecture proof `FireflySentinel/bost-conjecture`, claimed Matveev-Jaco-Rubinstein AI proof `nijingxing/*`, and the Quanta-reported ETH refutation + November RH claim (secondary reporting; primary papers not yet located).\n")
md.append("## SOP-19 Interpose Hits (Top 5 P0, domain-stripped per Law 5)\n")
md.append("| Item | Pillar hits | Primitives | Action |")
md.append("|---|---|---|---|")
md.append("| `2612.33126` Vojta curvature proof | none | — | CONFIRM_NA (no exact-operator bridge yet) |")
md.append("| `2612.27652` Vojta/Silverman GCD | none | — | CONFIRM_NA |")
md.append("| `2612.32282` Kalai 3^d certified | optimization_quantization + pure_math_formal | minimax_lp_chebyshev, combinatorial_matroid_polytope | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION (nodes: track-s77, track-s204, track-s105, track-s21d) |")
md.append("| `2612.35433` Fractal uncertainty principle | architecture_silicon + pure_math_formal | fast_transform_fourier_hadamard, spectral_inertia_duality | AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION (nodes: track-s164, track-s156b, track-s204, track-s105) |")
md.append("| `2612.33470` Borodin-Kostochka | none | — | CONFIRM_NA |")
md.append("\nLaw-5 guard on all runs: `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.\n")
md.append("## Recommended Top 3 Portals to Excavate Next\n")
md.append("1. **Erdos #642 disproof claim** (`2612.28629` + `dumbjack/erdos-642-lean`): an active target allegedly DISPROVED with a Lean certificate — highest-value verification target; screen the Lean repo and primary preprint before any portal write.")
md.append("2. **Vojta height/GCD pair** (`2612.33126` + `2612.27652`): two independent December proofs of Vojta-type height inequalities and Silverman's GCD conjecture — direct convergence with the expedition's pure-math/formal pillar; excavate both and cross-check consistency.")
md.append("3. **Kalai 3^d certified proof** (`2612.32282`): already interpose-positive against optimization_quantization (polytope/LP primitives) and pure_math_formal (matroid polytope) — a certified combinatorial proof with exact-operator transfer potential into SiliQuant/point-charges tracks.\n")
md.append("---\n*Inventory: `RECENT_MATH_SOLVES_INVENTORY.json` (all 145 items with id/source/date/title/url/tier/status_tag/erdos_collision/pillar_bridge).*")
(WD/"RECENT_MATH_SOLVES_SWEEP.md").write_text("\n".join(md))

# Receipt
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
top8 = p0[:8]
rc = []
rc.append("# RECEIPT — LPI-298 Pass 3 Sweep Compile\n")
rc.append(f"- new_unportalled_total: {len(items)}")
rc.append(f"- p0_count: {len(p0)}")
rc.append(f"- p1_count: {len(p1)}")
rc.append(f"- p2_count: {len(p2)}")
rc.append(f"- erdos_collisions (active 14 targets): {len(collisions)} (#616 partial; #642 disproof claim x2)")
rc.append(f"- unverified_claims_flagged: {len(unverified)}")
rc.append(f"- SHA-256 RECENT_MATH_SOLVES_INVENTORY.json: {sha('RECENT_MATH_SOLVES_INVENTORY.json')}")
rc.append(f"- SHA-256 RECENT_MATH_SOLVES_SWEEP.md: {sha('RECENT_MATH_SOLVES_SWEEP.md')}")
rc.append("- Cross-checked already-portalled (excluded): 1337isnot1337/solved-conjectures (LPI-297), lsernau/abc-lean, lsernau/grh-lean")
rc.append("- Web fetches this pass: 0 (strictly local files + frontier_portals.md)\n")
rc.append("## Top 8 P0 one-liners")
for i in top8:
    rc.append(f"1. `{i['id']}` — {i['title'][:95]}")
(WD/"RECEIPT_LPI298_SWEEP.md").write_text("\n".join(rc) + "\n")
rc.append(f"- SHA-256 RECEIPT_LPI298_SWEEP.md (pre-hash): n/a (self)")
print("counts:", len(items), len(p0), len(p1), len(p2), len(collisions), len(unverified))
print("receipt lines:", len(rc))
print("INVENTORY sha:", sha('RECENT_MATH_SOLVES_INVENTORY.json'))
print("SWEEP sha:", sha('RECENT_MATH_SOLVES_SWEEP.md'))
print("RECEIPT sha:", sha('RECEIPT_LPI298_SWEEP.md'))
