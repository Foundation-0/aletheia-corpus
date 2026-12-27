#!/usr/bin/env python3
"""Build PORTAL_DAG.json, POLLOXDDD_FINDINGS.md (<=30L), and SHA256SUMS for PolloXDDD."""
import hashlib
import json
import pathlib
import re

OUT = pathlib.Path(__file__).resolve().parent
RAW = OUT / "raw"
IP = RAW / "interpose"

harvest = json.loads((RAW / "harvest_all.json").read_text())
profile = json.loads((RAW / "profile.json").read_text())

def sanitize(s):
    if not isinstance(s, str):
        return s
    return re.sub(r"/home/[A-Za-z0-9_.-]+", "$HOME", s)

fork_parents = {
    "kissat-OMEGA-ULTRA": "arminbiere/kissat",
    "lean4": "leanprover/lean4",
    "LLMfly": "nftechie/doomfly",
    "pequalnp-proofs": "open-goat/pequalnp-proofs",
    "pvsnp-A": "zizorobotics/pvsnp",
    "tt08-analog-template": "TinyTapeout/tt08-analog-template",
    "ttsky-CRYPTOGRAPHY-DESTROYER-OMEGA-INFINITY": "TinyTapeout/ttsky-verilog-template",
}

interpositions = {}
for f in sorted(IP.glob("*.json")):
    d = json.loads(f.read_text())
    hits = [
        {
            "pillar": p["pillar"],
            "score": p["score"],
            "matched_primitives": [
                m.get("primitive") if isinstance(m, dict) else str(m)
                for m in p.get("matched_primitives", [])
            ],
        }
        for p in d.get("pillar_matrix", [])
        if p.get("hit")
    ]
    interpositions[f.stem] = {
        "title": d.get("title"),
        "pillars_hit": d.get("pillars_hit"),
        "pillars_total": d.get("pillars_total"),
        "hits": hits,
        "rag_top5": [sanitize(str(r.get("id") or r.get("title") or r))[:120] for r in d.get("rag_hits", [])[:5]],
    }

innovations = [
    {
        "id": "M-1",
        "repo": "PolloXDDD/practical-lineal-pequalnp",
        "license": "NONE (cite math/ideas only, do not vendor)",
        "mechanism": "Modular Hadamard Derivative Lift (`research/walsh/README.md`, `formal/WalshLoss.lean`) + GF(2) Reachable-Subspace Transform",
        "bare_operator": "Eliminate pivot x in sparse deg-3 loss F=A(y)+(-1)^x B(y), min_x F = A-|B|. Because finite-difference derivative B=4(u-v) satisfies -q<=u-v<=p invariant across ALL prior eliminations, keep nonconstant coeffs mod M=2^k>4(p+q) (M=128 for p+q<=31) and lift EXACTLY via B=((R+4q) mod M)-4q even when total loss >> M. Factor incident tail supports modulo T_0 into GF(2) span V of rank r (r<=4, h<=16) and run Walsh transform ONLY on 2^r reachable sign patterns.",
        "verbatim_t0": "131,072-var grids: 11,075,592 / 16,777,226 allowed instructions; paired parity 2n+8-23g; quartic disjoint-choices GF(3) PC degree D*=max_i(d_i+g-i)=7 vs 340 tree-like res steps; 1M-var SAT clause in 8,000,016 insns on 4,000,004 B.",
        "transfers_to": ["math0", "SiliKernels", "Weft", "WD-CSD v5.1"],
    },
    {
        "id": "M-2",
        "repo": "PolloXDDD/OMEGA-AlphaZeroSAT",
        "license": "MIT",
        "mechanism": "1,954-param Scale-Invariant Polarity-Paired Bipartite Message-Passing Net (`omega/network.py`, `WIDTH=16`, `ROUNDS=2`) + Bounded-Chunk FP64 Pool",
        "bare_operator": "Zero shape-bound trainable tensors; explicit Z_2 literal-sign equivariance (`other = rows.view(-1,2,WIDTH).flip(1)` -> cat `[rows,other,msg]`); chunked `index_add_` bounds transient gather memory to `chunk*WIDTH`; `_pool` accumulates in bounded FP64 blocks when N>4096 to avoid FP32 dot bias across repeated components without a full FP64 graph copy; feeds `set_phases` into exact CaDiCaL + DRAT-trim check.",
        "verbatim_t0": "1,954 params processes 20 -> 1,000,000 active vars (4,250,000 clauses, 12,750,000 literal occ -> 2,000,000 scores in 1 graph).",
        "transfers_to": ["Stage-3 FC-Net v3.1", "orda-aska", "SiliKernels", "math0"],
    },
    {
        "id": "M-3",
        "repo": "PolloXDDD/linear-pequalnp-finder + PolloXDDD/lineal-pequalnp",
        "license": "NONE (cite workflow/ideas only)",
        "mechanism": "Autonomous GitHub Actions Levin/CEGIS Loop + Lean-Proved Necessary-Condition C++ Pre-Filters (`native/Initial.lean` -> `proofshape.hpp`) + Brainfuck Generator",
        "bare_operator": "Elias-gamma universal search (L=2 floor(log2(i+1))+1, budget 2^(j-L)) allocating compute over literal specs + Brainfuck programs; Lean-proved necessary theorems compiled into C++ pre-filters BEFORE invoking kernel; untrusted search strictly separated from trusted Lean checker; durable 5-min cursor pushes to dedicated `progress`/`levin-progress` branch under content-addressed `runs/<sha256>` + README auto-render (`<!-- sat-search-status:start -->`).",
        "verbatim_t0": "`lineal-pequalnp` `progress` (+2758/-21): 550,560,000 cum iters, 276,030,320 eval, 0 empirical survivors, 213 pending trace certs, target=False. `linear-pequalnp-finder`: Levin phase 80, idx 55,796,182, explorer idx 9,074,490,998,784, 0 certs.",
        "transfers_to": ["Aletheia", "math0", "SiliKernels"],
    },
    {
        "id": "M-4",
        "repo": "PolloXDDD/P-NP-PSPACE-LEAN4",
        "license": "NONE (cite method only; Apache-2.0 on P-NP-PSPACE-Formalization)",
        "mechanism": "Init-only Adversarial Meta-Logic Audit (`Arbitrary.unknown_iff`, `Positive.positive_iff`, `QBF.exactly_one_query`) + Self-Contained HTML Truth Explorer",
        "bare_operator": "Formalize an ambiguous paper's unspecified semantics by quantifying over ALL custom object syntaxes (`Reading`); prove that even allowing contradictions (paraconsistent LP/4-valued Kripke), soundness of positive support alone reduces to the ordinary claim; count exact oracle queries (`exactly_one_query`: 5(n+1) steps w/ 1 TQBF query, fails w/ 0); ship standalone `docs/Explorador.html` showing 4,096 Lean-evaluated assignments.",
        "verbatim_t0": "Lean 4.37.1, Init-only (0 Mathlib, 0 sorryAx/trustCompiler/custom axioms, leanchecker replayed; docs/axiomas.txt audited: strictly {propext, Classical.choice, Quot.sound}).",
        "transfers_to": ["Aletheia", "math0"],
    },
    {
        "id": "M-5",
        "repo": "PolloXDDD/Artificial-Super-Intelligence (NOEMA v0.2.0) + PolloXDDD/pnp-trial-astra-repo",
        "license": "Apache-2.0 (NOEMA) / MIT (pnp-trial-astra-repo)",
        "mechanism": "Zero-Init Persistence-Anchored Self-Improvement Promotion Gate + Exact Rational LP Price Certificates (`cover_prices.py`) + `MANIFEST.tsv`",
        "bare_operator": "NOEMA: output heads zero-init (equals persistence baseline), ensemble-disagreement exploration, promotion requires >=0.5% val MSE gain AND <=2% worst-scenario regression AND paired per-episode lower bound, atomic champion rollback (rejected candidates never touch weights/Adam state). `pnp-trial-astra-repo`: exact `fractions.Fraction` piecewise-linear price/step-packing LP certificates + `MANIFEST.tsv` (path, byte count, SHA-256, Git OID, storage type).",
        "verbatim_t0": "NOEMA v0.2.0 tested on PhysicsPlayground (32 obs, 4 act, 3-model ensemble); pnp-trial-astra-repo v20 tracks finite checks through length 10.",
        "transfers_to": ["Aletheia", "Stage-3 FC-Net v3.1", "math0", "SphereMap-LUT4/LUT2-g64"],
    },
    {
        "id": "M-6",
        "repo": "PolloXDDD/OMEGA-Fourier-IFS-SAT-Engine + OMEGA-ULTRA-INFINITY + bolch-sat + D-CTC",
        "license": "MIT (Fourier-IFS, D-CTC) / Apache-2.0 (ULTRA-INFINITY, ALPHA-OMEGA) / NONE (bolch-sat)",
        "mechanism": "ADD/ROBDD Quotient Backward Walsh Transfer + Zero-Tolerance GDSII/OASIS Negative-Control Metrology + Balanced-Readout Shot Inversion + Honest Negative Results",
        "bare_operator": "Fourier-IFS replaces DPLL backtracking with exact clause-local Walsh kernels over canonical reduced ADD/ROBDD quotient (measures quotient width, not tree depth). OMEGA-ULTRA-INFINITY runs GDSII-vs-OASIS zero-tol comparison + 4 planted negative controls (missing via, dup via, power short, broken tap) and explicitly reports submission hold & single-net RC collapse. `bolch-sat` splits shots 50/50 flipping physical measurement basis to cancel readout bias. `D-CTC` reports honest null result on 23 QPU jobs (`ibm_kingston` 441,088 shots).",
        "verbatim_t0": "ULTRA-INFINITY: 1,000x1,000 Via4 joints (599.72x629.67 um), 0 DRC/LVS/antenna markers, 9 pre-fill density viol; `bolch-sat` 6th-round 2058 zeros / 2038 ones (0.16785% ideal exact word prob); `D-CTC` 10 Kingston jobs / 5,248 circuits / 441,088 shots / 151s QPU.",
        "transfers_to": ["Aletheia", "SiliKernels", "ANE Q15.16", "math0"],
    },
]

unlocks = [
    {
        "rank": "U-1",
        "lock_pillar": "math0 + SiliKernels + Weft (Exact Discrete Optimization / Loss Minimization)",
        "key_operator": "M-1 Modular Hadamard Derivative Lift (`B=((R+4q) mod M)-4q` with `M=2^k>4(p+q)`) + GF(2) reachable-subspace `2^r` Walsh transform",
        "ev_cost_q": "high/low (stdlib math, zero-Mathlib Lean 4 pattern)",
        "law5_obstruction": "Only accepts width<=3 terms & rank r<=4 (h<=16) / <=16 live keys; exceeding representation cap forces fallback to complete solver (not a P=NP algorithm).",
        "stage1_gate": "Implement exact-Z Python verifier of modular lift across all p+q<=31 (11,440 signed diffs) + compare against naive Walsh on structured lattice/codebook rounding losses (target: 0 mismatch, >=4x smaller intermediate width).",
    },
    {
        "rank": "U-2",
        "lock_pillar": "Stage-3 FC-Net v3.1 + orda-aska + SiliKernels (Scale-Invariant Graph/KV Steering)",
        "key_operator": "M-2 1,954-param Z_2 polarity-paired bipartite net + bounded-chunk `index_add_` + chunked FP64 `_pool` (for N>4096)",
        "ev_cost_q": "high/low (MIT clean license, drops straight into CPU/Metal)",
        "law5_obstruction": "Input capacity scaling (1M vars) != search quality; MCTS checkpoint trained at 12-20 vars; policy hints never certify UNSAT.",
        "stage1_gate": "Test chunked FP64 `_pool` precision drift vs FP32 on N=65,536..131,072 KV/graph vectors (also directly applicable to `WD-CSD v5.1` attention-mass reduction!) and Z_2 paired equivariance on Stage-3 FC-Net constraint heads.",
    },
    {
        "rank": "U-3",
        "lock_pillar": "Aletheia + math0 (Autonomous Search & Formal Hygiene)",
        "key_operator": "M-3 Lean-proved necessary-condition C++ pre-filters (`Initial.lean`->`proofshape.hpp`) + content-addressed CI cursor branch (`runs/<sha256>`) + M-4 adversarial `Reading` syntax-quantified audit",
        "ev_cost_q": "high/low (process/architecture transfer; no code vendoring from unlicensed repos)",
        "law5_obstruction": "Hosted CI runner caps (6h/35d) & no termination guarantee; pre-filters only prune provably impossible candidates.",
        "stage1_gate": "Add Lean-proved necessary-condition pre-filter check before heavy `leanchecker`/search dispatch on next `math0` Taletskii core-`{4,5,6}` enumeration + evaluate `MANIFEST.tsv` (path, size, SHA-256, Git OID) for expedition release seals.",
    },
    {
        "rank": "U-4",
        "lock_pillar": "Stage-3 FC-Net v3.1 + Aletheia + SphereMap (Promotion Gates & Rational LP Pricing)",
        "key_operator": "M-5 NOEMA zero-init persistence-anchored promotion gate (`>=0.5%` gain, `<=2%` worst-slice regression, atomic rollback) + `cover_prices.py` exact-Q piecewise-linear LP certificates",
        "ev_cost_q": "med-high/low (Apache-2.0 / MIT clean licenses)",
        "law5_obstruction": "NOEMA warns adaptive reuse of validation set lacks strict 95% future-gain guarantee (echoes our R1 holdout discipline!).",
        "stage1_gate": "Port NOEMA worst-slice regression cap + atomic rollback check into Stage-3 v3.1 multi-task eval gate (`8` LM + `8` task slices) & cross-check `cover_prices.py` Q-rational dual certificate format against `SphereMap` knapsack/bit-allocation bounds.",
    },
    {
        "rank": "U-5",
        "lock_pillar": "SiliKernels + ANE Q15.16 + Aletheia (Negative-Control Metrology & Balanced Bias Cancel)",
        "key_operator": "M-6 zero-tolerance stream comparison + 4-fault negative-control suite + `bolch-sat` 50/50 flipped-basis readout bias cancellation + `ADD/ROBDD` quotient-width accounting",
        "ev_cost_q": "med/low (MIT/Apache-2.0; high verification leverage)",
        "law5_obstruction": "Balanced basis flipping doubles shot/sample count; ADD quotient width explodes on unstructured random instances.",
        "stage1_gate": "Check symmetric sign-flip bias cancellation (`+x/-x` paired eval) on `ANE Q15.16` rounding asymmetry and add `4`-fault negative-control self-test pattern (missing/dup/short/broken) to cross-silicon tile packer.",
    },
]

pr_queue = [
    {
        "id": "PRQ-POLLOX-01",
        "repo": "https://github.com/PolloXDDD/omega-pnp-gpu",
        "license": "NONE",
        "has_contributing": False,
        "file": "README.md",
        "defect": "Placeholder URL `https://github.com/YOUR-USERNAME/omega-pnp-gpu` left in README.",
        "status": "NEEDS_VERIFICATION",
        "next_action": "Low-priority doc fix; no vendoring (unlicensed).",
    },
    {
        "id": "PRQ-POLLOX-02",
        "repo": "https://github.com/PolloXDDD/practical-lineal-pequalnp",
        "license": "NONE (28/53 non-fork repos lack LICENSE)",
        "has_contributing": False,
        "file": "LICENSE",
        "defect": "No LICENSE on high-signal repos (`P-NP-PSPACE-LEAN4`, `lineal-pequalnp`, `linear-pequalnp-finder`, `practical-lineal-pequalnp`, `bolch-sat`, `ML-KEM-to-SAT`).",
        "status": "NEEDS_VERIFICATION",
        "next_action": "T1 governance: cite math/ideas only; never vendor code without explicit MIT/Apache-2.0 license.",
    },
]

dag = {
    "schema": "aletheia.portal_dag.v1",
    "generated_date": "2026-12-26",
    "portal": "PolloXDDD",
    "profile": {k: profile.get(k) for k in ("login", "name", "public_repos", "followers", "following", "created_at")},
    "huggingface_repos": 0,
    "constraints": {"gpu": 0, "lean_runs": 0, "claude_h4": 0, "git_push": 0},
    "totals": {
        "public_repos": len(harvest),
        "non_fork_repos": sum(not r["fork"] for r in harvest),
        "fork_repos": sum(bool(r["fork"]) for r in harvest),
        "orig_no_license": sum((not r["fork"]) and (not r["license"]) for r in harvest),
        "non_default_branch_repos": sum(bool(r["non_default_branches"]) for r in harvest),
        "open_pr_repos": sum(bool(r["open_prs"]) for r in harvest),
    },
    "fork_parents": fork_parents,
    "starred_external_graph": [
        "plasma-ai/collatz", "anthropics/crypto-notes", "dmeoli/AlphaZeroSAT",
        "mccorvie/riemann-masullo", "pascalkuthe/OpenVAF", "fortnow/AI-Papers",
        "google-research/symmetric-q-stability-lean", "sbrugman/levin-program-search",
        "AxiomMath/CollatzPositiveDensity", "google/anneal", "manolesc/ExoticFourSphere",
        "CBirkbeck/resolutionOfSingularities",
    ],
    "repos": [
        {
            "name": r["name"],
            "fork": r["fork"],
            "fork_parent": fork_parents.get(r["name"]),
            "stars": r["stars"],
            "language": r["language"],
            "license": r["license"],
            "default_branch": r["default_branch"],
            "pushed_at": r["pushed_at"],
            "has_contributing": r["has_contributing"],
            "branches_fetched": len(r["branches"]),
            "non_default_branches": r["non_default_branches"],
            "open_prs_count": len(r["open_prs"]),
            "readme_bytes": r["readme_len"],
            "outbound_url_count": len(r["outbound_urls"]),
            "description": (r["description"] or "")[:160],
        }
        for r in harvest
    ],
    "innovative_mechanisms": innovations,
    "sop19_interpositions": interpositions,
    "sop22_unlocks": unlocks,
    "sop23_pr_queue": pr_queue,
}

dag_path = OUT / "PORTAL_DAG.json"
dag_text = json.dumps(dag, indent=2)
assert "/home/" not in dag_text, "unix_home_path leak in PORTAL_DAG.json"
dag_path.write_text(dag_text)

lines = [
    "# Portal Excavation: `PolloXDDD` (Kaoru Aguilera Katayama, 2026-12-26)",
    "- **Counts & Graph (CPU-only, `0` GPU/Lean/H4/push):** **`60` public repos** (`53` orig, `7` fork; **`0` HF repos**, `0` orgs, `0` open PRs); `28/53` orig lack `LICENSE` (T1: math/workflow only, do NOT vendor). Clean `MIT`/`Apache-2.0`: `OMEGA-AlphaZeroSAT` (`MIT`), `pnp-trial-astra-repo` (`MIT`), `D-CTC` (`MIT`), `OMEGA-Fourier-IFS-SAT-Engine` (`MIT`), `NOEMA`/`Artificial-Super-Intelligence` (`Apache-2.0`), `P-NP-PSPACE-Formalization` (`Apache-2.0`), `OMEGA-ULTRA-INFINITY`/`ALPHA-OMEGA` (`Apache-2.0`).",
    "- **Fork Parents (`7`):** `kissat-OMEGA-ULTRA<-arminbiere/kissat`, `lean4<-leanprover/lean4`, `LLMfly<-nftechie/doomfly`, `pequalnp-proofs<-open-goat/pequalnp-proofs`, `pvsnp-A<-zizorobotics/pvsnp`, `tt08-analog-template<-TinyTapeout`, `ttsky-...<-TinyTapeout`. Starred graph: `plasma-ai/collatz`, `anthropics/crypto-notes`, `google/anneal`, `google-research/symmetric-q-stability-lean`, `sbrugman/levin-program-search`, `mccorvie/riemann-masullo`, `fortnow/AI-Papers`, `manolesc/ExoticFourSphere`.",
    "- **SOP-9 Non-Default Branches (`6` repos):** `lineal-pequalnp` `progress` (**`+2758/-21`**, `550,560,000` iters, `0` survivors, `213` pending certs, `target=False`); `ALPHA-OMEGA` `transverse-access` (`+9/-0`, `2400` contacts, `2360` NWell gap fixes) & `physical-prototype` (`+4/-0`); `linear-pequalnp-finder` `levin-progress` (phase `80`, idx `55,796,182`, explorer `9.07e12`) & `fix/sat-cursor-memory` (`+0/-32`); `practical-lineal-pequalnp` `research/sparse-sat` (`+0/-7`); `lean4` fork `pnp-quaternion-formalization` (`+4/-0`, cached toolchain); `pequalnp-proofs` fork `kaoru/resultados-sat` (`+1/-0`).",
    "- **Epistemic Integrity (Law 4):** Despite wild repo titles (`P=NP`, `CRYPTOGRAPHY-DESTROYER`, `D-CTC`), recent Dec-2026 repos are notably honest: `D-CTC` reports null QPU result (`10` `ibm_kingston` jobs, `441,088` shots), `ULTRA-INFINITY` reports submission hold + single-net RC collapse (`0` speedup), `bolch-sat` reports `0.16785%` exact word prob, `lineal-pequalnp` reports `target=False`, `P-NP-PSPACE-LEAN4` audits `P=NP=PSPACE` paper (`axiomas.txt`: strictly `{propext, Classical.choice, Quot.sound}`, `0` `sorryAx`/`trustCompiler`).",
    "## Innovative Bare-Operator Mechanisms (`Stage A -> B`, PI Lens)",
    "- **`M-1` Modular Hadamard Derivative Lift + GF(2) Reachable Subspace (`practical-lineal-pequalnp/research/walsh/`, NO LIC):** In `F=A(y)+(-1)^x B(y)`, `min_x F=A-|B|`, finite-diff `B=4(u-v)` keeps `-q<=u-v<=p` invariant across ALL eliminations -> store nonconstant coeffs mod `M=2^k>4(p+q)` (`M=128` for `p+q<=31`) and lift EXACTLY via `((R+4q) mod M)-4q` even when loss `>> M`. Factor tail supports mod `T_0` into GF(2) span `V` (rank `r<=4`, `h<=16`); transform ONLY `2^r` reachable patterns. `131,072`-var grid: `11,075,592/16,777,226` insns; GF(3) PC degree `D*=max(d_i+g-i)=7` vs `340` res steps -> **`math0`, `SiliKernels`, `Weft`**.",
    "- **`M-2` `1,954`-Param Polarity-Paired Sparse Bipartite Net (`OMEGA-AlphaZeroSAT/omega/network.py`, MIT):** Zero shape-bound tensors (`WIDTH=16, ROUNDS=2`); explicit `Z_2` negation symmetry (`other=rows.view(-1,2,WIDTH).flip(1)` -> `[rows,other,msg]`); chunked `index_add_` bounds gather RAM to `chunk*WIDTH`; **bounded-chunk FP64 `_pool`** (for `N>4096`) prevents FP32 dot bias across repeated components w/o full FP64 copy; feeds `CaDiCaL set_phases` + DRAT-trim check. `1,000,000` vars / `4.25M` clauses / `12.75M` occ -> `2M` scores in 1 graph -> **`Stage-3 FC-Net v3.1`, `WD-CSD v5.1`, `orda-aska`, `SiliKernels`**.",
    "- **`M-3` CI-Driven Levin/CEGIS + Lean-Proved C++ Pre-Filters (`linear-pequalnp-finder` + `lineal-pequalnp`, NO LIC):** Elias-gamma universal search (`L=2 floor(log2(i+1))+1`, budget `2^(j-L)`) over literal specs + Brainfuck generators; compiles Lean-proved necessary conditions (`native/Initial.lean` -> `proofshape.hpp`) into C++ pre-filters BEFORE kernel check; pushes content-addressed `runs/<sha256>` cursors every 5 min to `progress` branch before proof phase + auto-renders README status -> **`Aletheia`, `math0`**.",
    "- **`M-4` Init-Only Adversarial Meta-Logic Audit (`P-NP-PSPACE-LEAN4`, NO LIC):** Quantifies over arbitrary custom syntaxes (`Arbitrary.unknown_iff`), proves paraconsistent positive-support soundness still reduces to ordinary claim (`Positive.positive_iff`), counts exact oracle calls (`QBF.exactly_one_query`: `5(n+1)` steps w/ 1 query, fails w/ 0), ships standalone HTML 4,096-row Lean truth explorer (`docs/Explorador.html`) -> **`Aletheia`, `math0`**.",
    "- **`M-5` Persistence-Anchored Promotion Gate + Exact-Q LP Prices (`NOEMA v0.2.0` Apache-2.0, `pnp-trial-astra-repo` MIT):** Zero-init heads = persistence baseline; promote iff `>=0.5%` val MSE gain AND `<=2%` worst-slice regression AND paired per-episode lower bound + atomic champion rollback. `cover_prices.py` checks piecewise-linear price/step-packing LP duals in exact `fractions.Fraction`; `MANIFEST.tsv` seals `(path, bytes, sha256, git_oid, storage_type)` -> **`Stage-3 v3.1`, `Aletheia`, `SphereMap`, `math0`**.",
    "- **`M-6` ADD/ROBDD Quotient Walsh + 4-Fault Negative-Control Metrology (`Fourier-IFS` MIT, `ULTRA-INFINITY` Apache-2.0, `bolch-sat`):** Exact backward Walsh transfer tracking quotient width instead of tree depth (`0` backtracking); GDSII-vs-OASIS zero-tol diff + 4 planted negative controls (missing/dup via, power short, broken tap); `bolch-sat` 50/50 basis-flip shot pairing cancels readout bias -> **`Aletheia`, `ANE Q15.16`, `SiliKernels`**.",
    "## SOP-19 Interposition (`portal_ingest_interpose.py`, 6 stripped packets)",
    "- `walsh_modular_derivative_lift` `2/7` (arch `s=2`, opt `s=2`); `sparse_az_1954_param_bipartite` `2/7` (bio `s=1`, opt `s=1`); `levin_cegis_prefilter_workflow` `2/7` (arch `s=1`, math `s=1`); `pnp_pspace_modal_audit_harness` `2/7` (math `s=3`, verif `s=1`); `noema_promotion_gate_and_cover_prices` `4/7` (opt `s=2`, arch/math/verif `s=1`); `omega_fourier_add_and_silicon_negctrl` `2/7` (arch `s=2`, opt `s=1`).",
    "## SOP-22 Ranked Unlocks (`U-1..U-5`, Obstructions & Stage-1 Gates) + SOP-23",
    "- **`U-1` (`math0`/`SiliKernels`/`Weft`):** `M-1` modular Walsh lift + `2^r` subspace. *Obstruction:* cap `w<=3, r<=4, <=16` live keys. *Gate:* exact-Z check across `11,440` diffs (`p+q<=31`) + `>=4x` width cut.",
    "- **`U-2` (`Stage-3 v3.1`/`WD-CSD v5.1`/`orda-aska`):** `M-2` `Z_2`-paired sparse net + bounded FP64 `_pool`. *Obstruction:* capacity != reasoning. *Gate:* FP64 `_pool` vs FP32 drift @ `N=65K..131K`.",
    "- **`U-3` (`Aletheia`/`math0`):** `M-3` Lean-proved pre-filters + `runs/<sha256>` cursor + `M-4` meta-audit. *Obstruction:* CI time caps. *Gate:* pre-filter Taletskii core-`{4,5,6}` search + `MANIFEST.tsv` test.",
    "- **`U-4` (`Stage-3 v3.1`/`SphereMap`/`Aletheia`):** `M-5` worst-slice gate + atomic rollback + Q-LP `cover_prices`. *Obstruction:* adaptive val reuse lacks 95% bound. *Gate:* wire into 8-LM+8-task eval.",
    "- **`U-5` (`ANE Q15.16`/`SiliKernels`/`Aletheia`):** `M-6` `+x/-x` bias-cancel + 4-fault negative controls. *Obstruction:* `2x` samples. *Gate:* ANE sign-symmetry check + tile-packer fault injection.",
    "- **SOP-23:** `PRQ-POLLOX-01` (`omega-pnp-gpu/README.md` placeholder `YOUR-USERNAME`, `NEEDS_VERIFICATION`); `PRQ-POLLOX-02` (`28/53` orig missing `LICENSE`, T1 cite-only).",
    "- **Artifacts:** `$HOME/Projects/expedition/scratch/sprint_dec24/portal_polloxddd/{POLLOXDDD_FINDINGS.md,PORTAL_DAG.json,SHA256SUMS}` (raw fetches in `raw/`).",
]
findings_text = "\n".join(lines) + "\n"
assert len(lines) <= 30, f"Too many lines: {len(lines)}"
assert "/home/" not in findings_text, "unix_home_path leak in POLLOXDDD_FINDINGS.md"
f_path = OUT / "POLLOXDDD_FINDINGS.md"
f_path.write_text(findings_text)

def sha256(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

sums = f"{sha256(f_path)}  POLLOXDDD_FINDINGS.md\n{sha256(dag_path)}  PORTAL_DAG.json\n"
(OUT / "SHA256SUMS").write_text(sums)
print(f"WROTE POLLOXDDD_FINDINGS.md ({len(lines)}L, {len(findings_text)}B) sha256={sha256(f_path)[:16]}")
print(f"WROTE PORTAL_DAG.json ({len(dag_text)}B) sha256={sha256(dag_path)[:16]}")
