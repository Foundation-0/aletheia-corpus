# Excavation Brief — Portal Batch dec27_c (T0, lossless)

Date: 2026-12-27 | Mode: CPU-only (`CUDA_VISIBLE_DEVICES=""`) | Raw T0 in `raw_t0/`

## Portal 1 — quantizedreza/Computational-Physics (SOP-9 / SOP-10)

**SOP-9 inventory** (`raw_t0/quantizedreza/{repo,branches,pulls,tags,issues,tree}.json`):
- Default branch `main`; **only 1 branch, 0 open PRs, 0 tags, 0 open issues**. Size 19.3 MB → shallow-cloned (90 files, Jupyter-notebook dominant).
- Content: educational computational-physics notebooks — `complex/` (logistic map, bifurcation, Brownian/Langevin Euler–Maruyama), `materials/` (Rahemi work-function eq. φ(T)=φ0−γ(kT)²/φ0 + MCMC), `nuclear/` (Monte Carlo), `particle-physics/` (decay signal processing), `planetary/` (MCMC temperature trends, seismicity, brownian.py).
- Assessment: standard numpy methods, no novel integrators/solvers. SOP-23 candidate: fixed-dt Euler–Maruyama without weak-order/stability analysis; MCMC trends without convergence diagnostics — upstream-PR material is thin.

**SOP-10 author graph** (`author_repos.json`, 11 public repos): high-signal siblings — `Data-Analysis-For-Physics` (Jupyter), `FBPINNs` (physics-informed neural networks, 2026-05), `Temperature-WorkFunction` (Python), `FeatureBased-Data-Assimilation`. No quantum/PDE/CUDA repos. Author = Reza Rahemi (Scripta Materialia 2015 work-function paper).

**Bare operators (Portal 1):** explicit Euler–Maruyama Langevin integration; Metropolis–Hastings/MCMC trend sampling; Monte Carlo transport; logistic-map iteration & bifurcation diagnostics; least-squares fit φ(T)=φ0−γ(k_BT)²/φ0; spectral signal processing of decay data.

## Portal 2 — Dujella `torsquad.html` (SOP-18)

**Harvest** (`raw_t0/dujella/torsquad.html` + `torsquad_parsed.json`): all **26 Kenku–Momose–Kamienny torsion structures** over quadratic fields parsed losslessly. Record highlights (B(T) ≥ r, field Q(√d)):
- Trivial torsion: **rank ≥ 36**, d=−3 [Li2,Vo]; Z/2Z: 28 (d=−1); Z/3Z: 22 (d=−3); Z/2ZxZ/2Z: 22 (cond. 23).
- **2026 records**: [Ad] Adzaga — Z/12Z rank ≥ 8 (cond. 9), preprint 2026; [Be] Benamara — Z/3ZxZ/3Z rank ≥ 10 over Q(√−3), preprint 2026; [CLR] Costa–Lozano-Robledo — rank ≥ 34, root number −1 over quadratic field (hexagonmath 2610.00280, 2026); [EKL]/[Li1][Li2]/[Si1] ICARM leaderboard curves (Oct 2026); [He] Helm pers. comm. 2026 (Z/2ZxZ/10Z, d=2740223761); [Na2] Najman pers. comm. 2026.
- Parity-Conjecture-conditional ranks: Z/8Z (11), Z/12Z (9), Z/2ZxZ/2Z (23), Z/2ZxZ/6Z (11) — **open unconditional-vs-conditional rank gaps**.

**Depth-1 outbound DAG** (`outbound_links.json`, 39 links): siblings fetched — `tors.html` (records over Q), `rankhist.html` (rank history), plus ICARM curve #5641 (`icarm_curve_5641.html`): Mordell curve y²=x³+k, a-invariants [0,0,0,0,10214076922742683600412098584941792089884], rank ≥ 18, **regulator of 18 witness points = 4560850669596653123947.28…**, full conductor/discriminant — ready-made BSD test curve.

**BSD convergence (Paper 7 / Papers 5–6/8):** these explicit high-rank, prescribed-torsion curves over K=Q(√d) are exactly the stress-test class for Strong BSD over number fields: torsion denominator #E(K)_tors·#E∨(K)_tors, regulator R_K, Sha(A/K), and quadratic-twist rank jumps (root-number −1 records like [CLR]). The parity-conditional gaps (Z/8Z 10→11 etc.) connect directly to Paper 3 Selmer finite-spanning certificates: an unconditional rank proof closes the gap BSD needs.

**Bare operators (Portal 2):** maximize Mordell–Weil rank r over quadratic fields with fixed torsion T; compute canonical heights/regulator of witness points; quadratic twists E^d and root numbers; 2-Selmer dimension; BSD quotient L(E,1)·#tors²/(Ω·Reg·Sha).

## Stage 3 — Interposition (`interpose_hits.json`)

**4/7 pillars hit**, 8 RAG hits, all `EXACT_OPERATOR_VERIFIED`:
1. `optimization_quantization` (score 3) — MCMC/Metropolis-Hastings ↔ `bayesian_surrogate_tree_mcmc`; siliquant/weft, Tracks S20b/S73/S86/S163.
2. `physical_engineering` — stochastic diffusion ↔ `stochastic_diffusion_landscape_control`; optifab, Foundation-0/point-charges.
3. `pure_math_formal` — constructivity ↔ Foundation-0/math0, quotient-lp-bounds, ramanujan (RAG-verified).
4. `architecture_silicon` (weak, score 1) — Fourier transform ↔ HoloSphere FWHT tracks.

## Top 3 follow-up strikes

1. **BSD stress-test harness** (Portal 2 → Paper 7): build Strong-BSD-over-number-fields checker on ICARM curve #5641 + torsquad record curves; target parity-conditional gaps (Z/8Z, Z/12Z). → `gpt-6.3-astra` (exact operator match, Paper 3/7 convergence).
2. **FBPINNs deep-dive** (Portal 1 sibling): audit physics-informed NN repo for PDE solver content vs our numerical-integrator pillar. → `claude-opus-5-6` (code-reading depth).
3. **MCMC operator transfer audit** (Portal 1 ↔ optimization_quantization hit): exact-operator transfer of Metropolis-Hastings trend sampling into surrogate-tree MCMC tracks. → `mistral-5-0-flash` (fast scan).
