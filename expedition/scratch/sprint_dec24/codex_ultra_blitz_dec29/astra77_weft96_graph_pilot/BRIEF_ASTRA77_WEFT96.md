# ASTRA-77 — Graph-Structured Inference Theory Counterexamples & Bounded CPU `2×2×2` Out-of-Template Pilot (`Moissanite-Labs/weft-loom#96`)

**Origin:** `Moissanite-Labs/weft-loom#96` ("Graph-structured inference: tokenization, attention and executable weight topology"), explicitly building on the `#65` negative control (`512/512` in-template tie) and coordinated with `Moissanite-Labs/kernels#103` (`ASTRA-75`/`ASTRA-76`).

**Mandatory Design Bedrock (`SOP27_WHY_PEEL_LPI436.md` + `ASTRA-76`):**
Read `$HOME/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SOP27_WHY_PEEL_LPI436.md` and `$HOME/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/raw_weft96.json` first!
1. **Why `#65` tied at `512/512` (Certificate α — Operator-Semigroup Quotient Collapse):** In-template operators were associative+commutative on path-like templates, so execution topology quotiented to `|Q| = 1`. Topology can strictly beat fixed schedules ONLY when **(i) joins are non-associative at fan-in $\ge 2$**, **(ii) operators are non-commutative**, AND **(iii) minimum vertex separator / cut rank $\ge 2$** (diamond / non-series-parallel DAG motifs).
2. **Why `kernels#110/#112/ASTRA-75/76` hit the upstream-edge boundary (Certificate β — Pairwise Classifier Impossibility):** Local/pairwise edge classifiers cannot determine edge binding/retraction status without global dependency-closure context; AND `ASTRA-76` showed a single global gate conflates uncontested assertions (`72/72` DOC competing choice vs `52/52` uncontested singleton drops) with contested adjudication, while BF16 batching introduced batch-size-dependent drift!
3. **Coordination rule (`#96` Handoff):** Do NOT duplicate the live 512K Qwen graph-memory chain in `kernels#103`; focus strictly on `#96 §E` (exact small-graph theory) and `#96 §D` (clean, bounded, deterministic **CPU-only** `2×2×2` out-of-template compositional pilot with exact budget matching!).

## Strict Execution Scope (100% CPU-Only: `CUDA_VISIBLE_DEVICES=""`)
Work inside `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra77_weft96_graph_pilot`. Leave GPU completely untouched (`CUDA_VISIBLE_DEVICES=""`).

### Part 1 — Exact-$\mathbb{Q}$ Theory Program (`weft-loom#96 §E`)
Construct, prove, and certify in **100% exact integer/rational arithmetic** (`int`, `fractions.Fraction`, ZERO floats, ZERO bare `assert`, ZERO `/` true-division):
1. **Theorem 1 (Semigroup-Quotient Collapse & Cut-Rank Separation):** Exact theorem & machine-checked witnesses over finite operator semigroups (`assoc+comm`, `assoc+non-comm`, `non-assoc+comm`, `non-assoc+non-comm`) characterizing exactly when execution-graph topology adds expressivity over every fixed linear/left-fold schedule, including explicit minimal diamond (`cut-rank >= 2`, `fan-in >= 2`) witnesses where NO linear schedule reproduces the DAG function over all inputs.
2. **Theorem 2 (Exact Small-Graph Counterexamples to Pairwise / Marginal Rank Heuristics, `#96 §E`):** Construct explicit minimal small-graph counterexamples (exact rational operator matrices / bilinear joins on small typed graphs) where:
   - every pairwise / marginal rank heuristic (greedy pairwise cut-rank, 1-hop edge-score ranking, or local operator-synergy marginal score) selects a strictly suboptimal or rank-deficient wiring, while
   - the global typed execution graph achieves full rank / exact zero error!
   - Quantify exact separator/cut rank, fan-in, dependency depth, and operator synergy (joint gain strictly exceeding sum of pairwise marginals — exact rational synergy gap $\Delta_{\text{syn}} \in \mathbb{Q}_{>0}$).
3. **Theorem 3 (Global Closure Obstruction — Certificate β Refinement):** Exact finite-graph witness showing pairwise edge features collide identically across distinct dependency-closure labels, AND showing how separating uncontested-singleton admission from contested-key adjudication avoids the global-threshold recall collapse observed in `ASTRA-76`.

### Part 2 — Preregistered Bounded CPU `2×2×2` Compositional Pilot (`weft-loom#96 §D`)
Freeze `PREREGISTRATION_ASTRA77.json` (SHA-256 sealed BEFORE running evaluation!) for a deterministic **CPU-only** compositional pilot testing **unseen out-of-template compositions**:
1. **Two Task Regimes (4th factorial axis per SOP-27!):**
   - **Regime A (Negative-Control Reproduction of `#65`):** Associative+commutative path-like templates — MUST reproduce the `#65` tie (rewiring $\approx$ fixed route $\approx$ retrieval) to prove our harness does NOT hallucinate fake topology gains!
   - **Regime B (Cut-Rank $\ge 2$ Non-Associative Non-Commutative DAG Compositions):** Unseen out-of-template compositions (held-out operator combinations, unseen DAG depths & diamond fan-in $\ge 2$ motifs, cut-rank $\ge 2$, adversarial distractors & retraction edges!). Zero overlap between train templates and held-out OOD compositions (verified by `DISJOINTNESS_AUDIT.json` = `0` conflicts).
2. **Full `2×2×2` Factorial (`8` arms) + `5` Mandatory Controls:**
   - Axes: `(A) Graph-aware tokenization` (`0/1`, construction cost explicitly charged!) × `(B) Graph-conditioned attention` (`0/1`, preserving transitive multi-hop paths!) × `(C) Executable weight topology` (`0/1`, reusable operator bank with typed fan-in/fan-out execution graph!).
   - Mandatory controls: `(1) Fixed-route schedule`, `(2) Nearest-example retrieval`, `(3) Cut-rank-matched random graph`, `(4) Matched-budget dense transformer / MoE baseline`, `(5) Oracle execution-graph ceiling`.
   - **Strict Matched Budget:** Equal parameter count, equal training tokens/steps, equal FLOPs/operator-calls, equal memory, and **exact batch-size-invariant deterministic CPU evaluation** (`>= 5` paired seeds!).
3. **Honest Preregistered Kill Gates (`KG-1`..`KG-4`):**
   - `KG-1` (Integrity & Hygiene): `0` train/OOD overlap, `#65` negative-control Regime A reproduces tie (no spurious win), exact budget parity verified, `100%` mutation kills (`0` survivors), `3x R4` byte-identical, `0` floats in exact theory verifier.
   - `KG-2` (Out-of-Template Compositional Win): On Regime B unseen cut-rank $\ge 2$ compositions (across `>= 5` paired seeds, paired Wilcoxon/sign test + exact seed-by-seed table), at least one structured arm strictly beats ALL matched baselines (`fixed-route`, `retrieval`, `cut-rank-matched random graph`, `matched dense/MoE`) at equal total compute (including graph-construction cost!) — OR honestly reports `FAIL` / `PARTIAL` with exact failure-bucket attribution!
   - `KG-3` (Attribution / Non-Oracle Survival): Verify whether gains survive WITHOUT oracle graph (inferred graph vs oracle ceiling gap reported honestly) and separate tokenization vs attention vs topology main effects + interaction synergy!
   - `KG-4` (Two-Timescale Fast-Wiring vs Weight-Only Control, `#96 §C`): Test frozen operator bank + learned wiring against matched parameter-only fine-tuning on novel unseen operator combinations.

## Deliverables & Verification Standard
Deliver inside `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra77_weft96_graph_pilot`:
1. `PREREGISTRATION_ASTRA77.json` (sealed before running the pilot)
2. `ASTRA77_WEFT96_REPORT.md` (concise, crystal-clear report with exact tables, honest PASS/FAIL verdict, `#65` negative-control baseline table, `kernels#103`/`ASTRA-76` coordination note, novelty check vs graph transformers / NMNs / MoE / neural algorithmic reasoning)
3. `verify_weft96_theory.py` (0-shared-code exact-$\mathbb{Q}$ verifier for Part 1 Theorems 1–3; ZERO floats, ZERO bare `assert`, ZERO `/` true-division, strict `argparse` exit 2, completeness ledger)
4. `run_weft96_pilot.py` (deterministic CPU `2×2×2` + controls runner, producing `PILOT_RESULTS.json` and `DISJOINTNESS_AUDIT.json`)
5. `mutate_weft96.py` (read-only-safe in-memory mutation suite covering theory verifier + pilot scoring/disjointness/budget guards; `100%` killed, `0` survivors, `0` misattributed)
6. `run_r4.py` + `R4_RECEIPT.json` + `SHA256SUMS.txt` (`3x R4` `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout & JSON, `0` stderr, AST clean on exact verifier, `--check` & `--write`)
- Zero `/home/<user>` paths, zero internal IDs in code/public-ready markdown, `PYTHONDONTWRITEBYTECODE=1`, `sha256sum -c SHA256SUMS.txt` RC=0, `python3 -I -B run_r4.py --check` RC=0.
