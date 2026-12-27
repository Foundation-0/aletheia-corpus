# Round 2 Adversarial Ping-Pong & Civilization Systems Build: EvidCert-Q (Any-Dependence Clinical/Genomic Evidence Certification + Exact kNN Geometry + OpenEvidence Upstream Fixes)

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Pure statistics, exact rational verification, numerical geometry, and clinical/scientific evidence integrity (ZERO external third-party dependencies in your core verifier `evid_cert_q/` — Python 3 stdlib ONLY; ZERO bare `assert`s — use explicit `if ...: raise ValueError(...)`).

## Context & Primary Evidence on Disk
Read these local files directly:
- `FULL_EXCAVATION_REPORT.md` (Round 1 full excavation of `openevidence/meridian` v0.24.0 + all 27 sibling public repos in `openevidence`, especially §§4, 5.2, 5.4, 7).
- `/tmp/excavate_openevidence/` (all 28 cloned public `openevidence` repos are already cached under `/tmp/excavate_openevidence/` — inspect them read-only; copy `meridian` and `fulcrum` into `deliverable/upstream_prs/` before creating any upstream patches!).

## Your Four Deliverables

### Deliverable 1: Independent Audit + Exact Sharp Theory of Any-Dependence `E(p)` Inverse Inflation (`deliverable/evid_cert_q/`)
Round 1 discovered that `openevidence/nomos` and `openevidence/fulcrum` share the exact analytic p-to-e calibrator
$$E(p) = \int_0^1 a p^{a-1}\,da = \frac{1 - p + p\log p}{p\log^2 p}, \quad E(1) = \frac{1}{2}$$
and constructed a 100-world finite counterexample (`r = 0.998992`) where inverting $E$ on the average $\bar E = \frac{1}{2}(E(p_1)+E(p_2))$ gives `8/100` false rejections at $\alpha = 0.05$ (`1.6x` inflation!).
1. **Independently reproduce AND prove the SHARP worst-case Type-I error inflation law** for inverting $E^{-1}\!\left(\frac{1}{m}\sum_{j=1}^m E(p_j)\right)$ under arbitrary dependence of $m$ valid super-uniform $p$-values ($m=2, 3, 4$, $\alpha \in \{0.05, 0.01, 0.001\}$):
   - Construct explicit exact-rational discrete-coupling witnesses (Fréchet-Hoeffding / cyclic tail-packing couplings!) proving the sharp achievable false-positive rate (e.g., how close to $m\alpha$ or higher can $P(E^{-1}(\bar E) \le \alpha)$ get under arbitrary dependence, AND under arbitrarily high positive correlation $r \to 1$?!).
   - Compare rigorously in exact rational arithmetic against:
     1. **Markov any-dependence e-to-p bound** $p_{\text{valid}} = \min(1, 1/\bar E)$ (certifying exact $P(p_{\text{valid}} \le \alpha) \le \alpha$ under ANY dependence!),
     2. **Vovk-Wang / harmonic / generalized-mean admissible calibrators** (proving exact admissibility boundaries and power-vs-validity tradeoffs!),
     3. **Exact rational e-BH multiple-testing FDR certificate** (proving exact $\text{FDR} \le \alpha$ under arbitrary dependence across $M$ clinical/genomic hypotheses without floating-point rounding drift!).
2. **Build `evid_cert_q` (Python 3 stdlib ONLY, ZERO bare `assert`s):**
   - `evidence_binder.py`: Closes the exact `openevidence/react-native-enriched-markdown` (`VerifiedText`) presentation-vs-derivation gap! Binds every displayed clinical/scientific assertion span to an immutable cryptographic & exact-rational certificate containing:
     - Source document / study span SHA-256 + exact universe & subgroup denominator manifest (forbidding silent rare-group omission!),
     - Exact rational e-value weights ($w_j \ge 0, \sum w_j = 1$) and outward-rounded exact rational bounds on $E(p_j)$ (computed via certified rational Taylor/series enclosures of $(1-p+p\log p)/(p\log^2 p)$ without trusting float64!),
     - Certified any-dependence combined e-value $\bar E$, conservative valid p-value $\min(1, 1/\bar E)$, and exact e-BH rejection set + abstention flag if support or estimability fails!
   - `check_evidence_cert.py`: **100% ZERO-SHARED-CODE** independent verifier (imports NOTHING from `evidence_binder.py`) returning distinct fail-closed statuses (`ACCEPT`, `MATH_REJECT`, `SCHEMA_REJECT`, `SCOPE_OMISSION_REJECT`, `EXEC_ERROR`).
   - `mutation_tests.py`: >=12 adversarial clinical/statistical mutations (dropped rare subgroup, inverse-E masquerading as valid p-value, tampered weight sum, swapped study span hash, silent NaN/zero-pad, uncalibrated post-selection look, float-injected JSON token, inflated e-BH rejection count) — verify `100%` valid ACCEPT, `100%` mutant REJECT (`0` crashes counted as kills!), and **byte-identical** JSON across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

### Deliverable 2: Exact Certified kNN Shell-Exclusion & Translation-Invariant Geometric Oracle (`deliverable/certified_knn/`)
Extend Round 1's `MERIDIAN` P0 cancellation catch (`Recall@15: 1.0 -> 0.153646` at `+10,000` translation) and `10,890`-case integer exclusion probe:
1. Build a **multi-dimensional ($d=2, 8, 24$) exact-rational & IEEE-754 outward-rounded certified kNN exclusion oracle** (`certified_knn_oracle.py`, stdlib ONLY, zero bare `assert`s):
   - Proves exact translation invariance (`Recall@15 = 1.0` at offsets `0`, `10^4`, `10^6`, `10^12`),
   - Certifies exact partition lower bounds $L(c) > R_k$ (strict inequality!) so zero true $k$-th shell members are ever dropped even under ties, contrasting against the buggy $L \ge R_k$ mutant and norm-expansion cancellation (`||x||^2 + ||y||^2 - 2 x.y`),
   - Independently verifies Round 1's **regular-tetrahedron Gram non-uniqueness counterexample** ($H = I - \frac{1}{4}\mathbf{1}\mathbf{1}^\top$, eigenvalues $1,1,1,0$) AND Round 1's **Horvitz-Thompson `-1/75` exact bias** in `megascale.py` (`14/75` vs `1/5`, plus exact closed-form bias formula for general 2-stratum populations $(N_1, N_2)$!).
   - Verify 3x R4 byte-identical JSON across `-I -B`, `-I -O -B`, `-I -B -W error`.

### Deliverable 3: Clean Upstream PR Staging Bundles (`deliverable/upstream_prs/`)
Copy `meridian` and `fulcrum` from `/tmp/excavate_openevidence/` (do NOT edit `/tmp/excavate_openevidence/` in place!) into `deliverable/upstream_prs/{meridian_copy,fulcrum_copy}` and build two razor-clean, minimal, high-impact upstream PR patches (first check each repo's `CONTRIBUTING.md`, `pyproject.toml`, and `tests/` conventions!):
1. **`01_meridian_metrics_and_megascale.patch`** (against `openevidence/meridian`):
   - Fix `benchmarks/metrics.py` cancellation (recenter / direct differences in float64 before ranking), explicit `query_ids` self-exclusion bug in `_exact_knn`, and expose omitted rare-class counts (`<3` probes) alongside macro purity;
   - Add targeted unit tests that FAIL on unpatched `meridian` (`+10,000` translation Recall@15 collapse, `_exact_knn` subset self-exclusion, rare-group omission, and `megascale.py` 5-point post-stratification vs Horvitz-Thompson exact inclusion test) and PASS cleanly after patching!
   - Run `pytest` on your new tests + affected existing tests (`CUDA_VISIBLE_DEVICES=""` using `$HOME/.venvs/aletheia-gpu/bin/python3` or system python matching available deps — record exact pass/fail counts!).
   - Write `PR_DRAFT_MERIDIAN.md` (clean public prose, ZERO em dashes U+2014, ZERO `/home/` paths, ZERO internal IDs, ending with `> Automated posting by agentic team with human oversight.`) and verify with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/upstream_prs/PR_DRAFT_MERIDIAN.md --dupes --strict` (`0/0` PASS!).
2. **`02_fulcrum_looks_counterexample_and_ebound.patch`** (against `openevidence/fulcrum`):
   - Add the minimal `100`-world `r = 0.998992` finite counterexample test to `tests/test_looks.py`, expose exact mean e-value and conservative `min(1, 1/mean_e)` any-dependence baseline in `looks.py` (without breaking any existing public API!), and qualify the inverse-$E$ docstring clearly;
   - Run `pytest` on `tests/test_looks.py` (before and after patch) and record exact pass counts!
   - Write `PR_DRAFT_FULCRUM.md` (ZERO em dashes, ZERO `/home/` paths, ZERO internal IDs, ending with `> Automated posting by agentic team with human oversight.`) and verify `verify_apros_gate.py --dupes --strict` (`0/0` PASS!).

### Deliverable 4: Formal T1-T4 `SOP27_WHY_PEEL_OPENEVIDENCE_MERIDIAN.md`, `FINDINGS.md`, and `SHA256SUMS`
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/SOP27_WHY_PEEL_OPENEVIDENCE_MERIDIAN.md` cleanly clearing `[ALETHEIA AUTO-SOP27]` across ALL six walls from Round 1 §7 plus our sharp `E^{-1}(\bar E)` worst-case inflation theorem (explicit T1/T2/T3/T4 layers, certified bedrock vs `FALSE_BEDROCK_SUSPECT` boundaries, recursive fold).
2. Seal `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` clean, `0` `__pycache__`, `0` `/home/` leaks in deliverable code/docs).
3. Write a compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/FINDINGS.md` (`<=38` lines) reporting:
   - Exact sharp worst-case false-positive inflation numbers for $E^{-1}(\bar E)$ ($m=2,3,4$ at $\alpha=0.05, 0.01$, plus high-correlation $r \to 1$ witness!),
   - `EvidCert-Q` verification verdict, mutation kill score, and `3x R4` SHA-256,
   - `certified_knn_oracle.py` multi-dimensional translation & `L > R` vs `L >= R` exclusion counts + `3x R4` SHA-256,
   - Upstream PR readiness for `openevidence/meridian` and `openevidence/fulcrum` (exact `pytest` before/after counts + `verify_apros_gate.py 0/0`),
   - `SHA256SUMS` count.

Execute completely and verify every single command on disk before finishing.
