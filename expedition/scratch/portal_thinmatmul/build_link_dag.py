#!/usr/bin/env python3
"""Build link_dag.json for izulin/thinmatmul (SOP-18, depth 1->2)."""
import json

D = {}
D["root"] = {
    "repo": "izulin/thinmatmul",
    "url": "https://github.com/izulin/thinmatmul",
    "head_sha": "e922bf6c181bb0025560e58036aafc817cf1a327",
    "scanned": "2026-12-18",
}
D["depth1_internal"] = [
    {"target": "main.pdf", "kind": "paper-pdf", "note": "typeset paper, 354751 bytes"},
    {"target": "main.tex", "kind": "paper-source", "note": "single-file LaTeX, 3227 lines, bibliography inline"},
    {"target": "formalization/README.md", "kind": "docs"},
    {"target": "formalization/lean/PROOF-MAP.md", "kind": "docs", "note": "theorem guide"},
    {"target": "formalization/verify.sh", "kind": "build-script"},
    {"target": "formalization/section-three/verify.sh", "kind": "build-script"},
    {"target": "formalization/audit/claims.tsv", "kind": "audit-index", "note": "maps manuscript labels to Lean statements"},
    {"target": "formalization/audit/Core.lean", "kind": "audit"},
    {"target": "formalization/audit/Real.lean", "kind": "audit"},
    {"target": "formalization/lean/ (693 files, stdlib-only core project, Lean 4.35.0-rc2)", "kind": "lean-core"},
    {"target": "formalization/lean-real/ (2132 files, Mathlib project)", "kind": "lean-mathlib"},
    {"target": "formalization/section-three/ (94 files, polynomial proof of Sec.3/App.C)", "kind": "lean-polynomial"},
]
D["depth1_author_graph_SOP10"] = [
    {"target": "https://github.com/izulin/rectmatmul", "kind": "sibling-repo",
     "note": "author's prior note: omega(1,k,1)<=2 for k<=1/2 in char 0 (alpha>=1/2), APSP 2.5->2.4999; Lean formalization; cited as [Uzn26] arXiv:2610.10494v2",
     "verified_live": True, "stars": 4, "updated": "2026-10-22"},
    {"target": "https://github.com/izulin/uwrbigdata", "kind": "sibling-repo",
     "note": "lecture notes, Univ. of Wroclaw (author affiliation context)", "verified_live": True, "stars": 4},
    {"target": "https://github.com/izulin/poppropsimul", "kind": "sibling-repo",
     "note": "population protocols simulator (Lua, 2019) - unrelated", "verified_live": True, "stars": 0},
    {"target": "https://github.com/izulin/stunning-robot", "kind": "sibling-repo",
     "note": "C++ repo (2019) - unrelated", "verified_live": True, "stars": 0},
]
D["depth1_bibliography"] = [
    {"key": "alves-bonatti-viana-2000-srb", "url": "https://doi.org/10.1007/s002220000057", "note": "SRB measures (dynamical systems; cited for Poisson/ergodic spacing argument)"},
    {"key": "alon-luby-1996-erasure", "url": "https://doi.org/10.1109/18.556669", "note": "erasure-resilient codes (packed-input/Word RAM section)"},
    {"key": "amanov-vandenberg-zuiddam-2026-polynomial-matmul", "url": "https://arxiv.org/html/2610.30054v1", "note": "polynomial matmul over every field, Thm 1.2 - background for omega(1,1,beta)"},
    {"key": "alman-yu-2025-leading-constant", "url": "https://doi.org/10.1137/1.9781611978322.61", "note": "SODA 2025 leading constant of MM"},
    {"key": "brockett-dobkin-1976-number-multiplications", "url": "https://doi.org/10.1137/0205041", "note": "rank (1+o(1))N^2 for <=log N columns, char != 2"},
    {"key": "coppersmith-1982-rapid-rectangular", "url": "https://doi.org/10.1137/0211037", "note": "beta_0 = 2/(5 log 5) ≈ 0.172, rank O(N^2 log^2 N)"},
    {"key": "erdos-1945-littlewood-offord", "url": "https://doi.org/10.1090/S0002-9904-1945-08454-7", "note": "anticoncentration - core of the factor-2 threshold argument"},
    {"key": "fazeli-vardy-yaakobi-2015-pir", "url": "https://arxiv.org/pdf/1505.06241v1", "note": "PIR low storage (packing/coding techniques)"},
    {"key": "gusev-bernal-neira-2026-singly-exponential", "url": "https://raw.githubusercontent.com/SECQUOIA/finite-extraction-matrix-multiplication/main/shifted-chains.pdf", "note": "exponent approaching 9/4, singly exponential construction"},
    {"key": "hopcroft-kerr-1971-inner-two", "url": "https://doi.org/10.1137/0120004", "note": "<N,2,N> in (3N^2+N)/2 products - matched by Example 2.1"},
    {"key": "kivva-2021-kronecker-rigidity", "url": "https://doi.org/10.4230/LIPIcs.MFCS.2021.68", "note": "Kronecker rigidity decomposition - used for short-list stopping rule"},
    {"key": "lee-2026-optimal-thin-rectangular-matrix-multiplication", "url": "https://arxiv.org/pdf/2612.07975v2", "note": "rank O_beta(N^2) for beta<beta_0 over every field - direct predecessor"},
    {"key": "lu-2026-polynomial-separation", "url": "https://arxiv.org/html/2610.18914v1", "note": "polynomial separation of shared tensor leg, arbitrary characteristic"},
    {"key": "navot-2026-nine-quarters-all-rings", "url": "https://doi.org/10.5281/zenodo.23268534", "note": "omega<=9/4 over associative rings"},
    {"key": "openai-2026-complex-matrix-rectangular", "url": "https://github.com/openai/math/tree/main/preprints/Complex-Matrix-Multiplication-Below-2.258-and-Rectangular-Bounds-September-24-2026", "note": "complex MM below 2.258 + rectangular bounds"},
    {"key": "openai-2026-matrix-nine-fourths", "url": "https://github.com/openai/math/tree/main/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026", "note": "omega<=9/4 upper bound - the background result this paper refines"},
    {"key": "pan-1980-fast-matrix-operations", "url": "https://doi.org/10.1137/0209027", "note": "classical fast matrix operations"},
    {"key": "pass-2026-polynomial-packings", "url": "https://arxiv.org/pdf/2610.28627v2", "note": "constructive proof of omega<=9/4 from polynomial packings"},
    {"key": "solomonik-blaser-2026-simultaneous-contraction", "url": "https://arxiv.org/pdf/2610.26563v2", "note": "simultaneous contraction Eq.(11) - the symmetric identity behind Example 2.1"},
    {"key": "shpilka-2026-explicit-nine-fourths", "url": "https://eccc.weizmann.ac.il/report/2026/281/", "note": "ECCC TR26-281 exposition + explicit algorithm for 9/4"},
    {"key": "spielman-1996-linear-time-codes", "url": "https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf", "note": "linear-time codes (Word RAM packing)"},
    {"key": "uznanski-2026-rectangular-polynomial-products", "url": "https://arxiv.org/html/2610.10494v2", "note": "AUTHOR'S OWN prior work (== izulin/rectmatmul), Cor 1.2 char-0 upper bounds"},
    {"key": "vassilevska-williams-2026-sharp-rectangular", "url": "https://people.csail.mit.edu/virgi/rectangularmultopt.pdf", "note": "matching LOWER bounds: exponents for rectangular MM are tight (Thm 1, Cor 2)"},
    {"key": "williams-2026-quasi-linear-rectangular", "url": "https://people.csail.mit.edu/rrw/ai-findings/rect-mm.pdf", "note": "quasi-linear time rectangular MM, Dec 13 2026"},
    {"key": "zhou-wang-2026-rectangular-rings", "url": "https://github.com/Hugin-Hilbert/rectangular-matmul-rings", "note": "shared-leg rectangular MM over arbitrary rings, Lean 4 proofs"},
]
D["depth2_verified_live"] = [
    {"target": "https://github.com/openai/math", "via": "openai-2026-*", "verified": "gh repo view OK, 21434 stars, preprints/ dir actively listing 2026 preprints"},
    {"target": "https://github.com/SECQUOIA/finite-extraction-matrix-multiplication", "via": "gusev-bernal-neira-2026", "verified": "gh repo view OK, AI-produced paper on finite extraction from convolution profiles for MM"},
    {"target": "https://github.com/Hugin-Hilbert/rectangular-matmul-rings", "via": "zhou-wang-2026", "verified": "gh repo view OK: 'exponent 9/4, dual exponent >= 1/2, shared-leg entropy, Lean 4 formal proofs' over arbitrary/noncommutative rings"},
    {"target": "https://github.com/izulin/rectmatmul", "via": "author graph", "verified": "gh repo view + README fetched; Lean formalization of the char-0 rectangular curve"},
    {"target": "https://github.com/leanprover-community/mathlib4.git", "via": "lake-manifest.json dependency", "verified": "declared dependency of formalization/lean-real"},
]
D["depth2_enumerated_not_fetched"] = [
    "arXiv:2610.30054v1, 2612.07975v2, 2610.18914v1, 2610.28627v2, 2610.26563v2, 2610.10494v2, 1505.06241v1 (cited preprints; not downloaded in this pass)",
    "DOI targets: 10.1007/s002220000057, 10.1109/18.556669, 10.1137/1.9781611978322.61, 10.1137/0205041, 10.1137/0207021, 10.1137/0211037, 10.1137/0209027, 10.1137/0120004, 10.1090/S0002-9904-1945-08454-7, 10.4230/LIPIcs.MFCS.2021.68, 10.5281/zenodo.23268534",
    "https://people.csail.mit.edu/virgi/rectangularmultopt.pdf (Vassilevska Williams lower bounds)",
    "https://people.csail.mit.edu/rrw/ai-findings/rect-mm.pdf (R. Williams quasi-linear rectangular)",
    "https://eccc.weizmann.ac.il/report/2026/281/ (Shpilka ECCC TR26-281)",
    "https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf",
    "https://raw.githubusercontent.com/SECQUOIA/finite-extraction-matrix-multiplication/main/shifted-chains.pdf",
]
D["patent_footer"] = {
    "note": "main.tex footnote: draft originally submitted 2026-12-11 as appendix to U.S. Pat. App. No. 64/218,085 and No. 64/219,851; republished as preprint 'without implied license'",
    "implication": "IP/license caution for any reuse of the construction (SOP-23 flag)",
}
D["ai_disclosure"] = "main.tex: 'The author obtained the results of this paper in cooperation with frontier AI models. The models also assisted in preparing the manuscript. The author takes full responsibility for its contents.'"

with open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_thinmatmul/link_dag.json", "w") as f:
    json.dump(D, f, indent=2)
print("link_dag.json written:",
      len(D["depth1_internal"]), "internal,",
      len(D["depth1_author_graph_SOP10"]), "author-graph,",
      len(D["depth1_bibliography"]), "bibliography,",
      len(D["depth2_verified_live"]), "depth2-verified")
