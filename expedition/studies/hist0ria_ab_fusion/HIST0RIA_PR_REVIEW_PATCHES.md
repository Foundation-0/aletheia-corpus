# Actionable PR Hardening Dossier — `hist0ria` 6-PR Cluster (A → B Fusion)

**Scope:** Read-only review and concrete, line-pinned hardening patches for all six `OPEN` Draft PRs in the `Foundation-0/hist0ria` excavation wave. No external repository or GitHub PR was modified; all patches are staged strictly locally for pre-merge review after blinded audit.

**Merge-Order Dependency (`SOP-18`):** All five spoke PRs cite `Foundation-0/hist0ria#1` as a `Draft` / `PR-only` source, while `hist0ria#1` (`ca267752`) cites all five downstream PRs in `README.md`. Freeze and merge `hist0ria#1` first (or pin its final post-CI commit), then update `aletheia#145` (`evidence/EXTERNAL_EVIDENCE.md:25`) and the spoke README links before undrafting.

---

## Summary Ledger

| # | Repository & PR | Head OID | CI Status (Observed) | Key Gaps Closed by Patch |
|---|---|---|---|---|
| 1 | `Foundation-0/hist0ria#1` | `ca267752` | None (`0/0`) | Missing CI workflow; recalled `F5`/`F6` figures & unread Hayashi (1997) in `F2`; no `mutate`/Lean |
| 2 | `Foundation-0/incentre-lattices#114` | `0e425763` | `3/3` (`studies/` skipped!) | `Makefile` & `verify.yml` never run `studies/`; 0 Lean proofs (drop-in `#113` `OrderedFieldQ2` lift) |
| 3 | `Foundation-0/bayt-al-hikma#27` | `e9459d12` | `7/7 SUCCESS` | 0 Lean proofs (drop-in `#26` `IntRingNorm` universal lift + W12 al-Ṭūsī cubic + `n_k` constant clarity) |
| 4 | `Foundation-0/cave-expedition#38` | `d7f305d2` | `22/22 SUCCESS` | `aletheia mutate` (`175` sites) `NOT_SHOWN`; add Bamana `RM(1,4)` ↔ `FWHT_16`/`U_64` spectral duality |
| 5 | `Foundation-0/math0#77` | `e67f6a4e` | `18/19` (+1 Lean running) | Missing `aletheia mutate` gate in CI; add Pure-`Init` Lean `4.36.0` `s(9)=103,049` certificate |
| 6 | `Foundation-0/aletheia#145` | `a43eba83` | `11/15` (+4 R4/R5 running) | Stale `EXTERNAL_EVIDENCE.md:25` pin (`f5704fc -> ca267752`); codify A→B Two-Phase Protocol |

---

## Patch 1 — `Foundation-0/hist0ria#1` (`ca267752`)

### Gap 1A: Zero CI Workflows (`statusCheckRollup: []`)
Add `.github/workflows/verify-hist0ria.yml` running `3x -I` isolated parity on both excavations, AST hygiene (`0` floats, `0` bare `assert`s), and `aletheia audit-check` + `mutate`:

```yaml
name: verify-hist0ria

on:
  push:
    branches: [main]
  pull_request:
  workflow_dispatch:

permissions:
  contents: read

jobs:
  exact-excavations:
    runs-on: ubuntu-latest
    timeout-minutes: 15
    strategy:
      fail-fast: false
      matrix:
        python-version: ["3.11", "3.12", "3.13"]
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1
        with:
          persist-credentials: false
      - uses: actions/setup-python@6d4fd22b20465ccc0f7354476588e8df7c9ca0e0
        with:
          python-version: ${{ matrix.python-version }}
      - name: 3x -I isolated verification (other-houses & transformed-fits)
        run: |
          set -euo pipefail
          for dir_script in \
            "excavations/other-houses:verify_other_houses.py:test_verify_other_houses.py" \
            "excavations/transformed-fits:verify_transformed_fits.py:test_verify_transformed_fits.py"; do
            IFS=: read -r d v t <<< "$dir_script"
            (
              cd "$d"
              python3 -I -B "$v" --check > "$RUNNER_TEMP/${v}.m1"
              python3 -I -O -B "$v" --check > "$RUNNER_TEMP/${v}.m2"
              python3 -I -B -W error "$v" --check > "$RUNNER_TEMP/${v}.m3"
              cmp "$RUNNER_TEMP/${v}.m1" "$RUNNER_TEMP/${v}.m2"
              cmp "$RUNNER_TEMP/${v}.m1" "$RUNNER_TEMP/${v}.m3"
              python3 -I -B "$t"
              python3 -I -O -B "$t"
              python3 -I -B -W error "$t"
            )
          done
      - name: Aletheia audit-check & mutation gate (Python 3.12)
        if: matrix.python-version == '3.12'
        run: |
          set -euo pipefail
          python3 -m pip install --no-deps "git+https://github.com/Foundation-0/aletheia@5fd1a241a83ad3c151265bd2039a204055e71f4b"
          python3 -B -m aletheia audit-check . --safety-scan --strict-ancestors
          python3 -B -m aletheia mutate excavations/transformed-fits/verify_transformed_fits.py \
            --work-root excavations/transformed-fits --guards require --max-mutants 0 --workers 4 \
            --test-cmd "python3 -I -B test_verify_transformed_fits.py"
```

### Gap 1B: Law 4 Primary-Source Honesty on `F2`, `F5`, and `F6`
In `excavations/transformed-fits/REPORT.md`:
- **Lines 15–16 & 99–115 (`F5` Plimpton 322 & `F6` Jing Fang):** Currently marked `Recalled` in prose, yet summarized in the top table without a `SOURCE_CHECK_REQUIRED` provenance status. Add explicit provenance gate tags and pin the exact primary editions required before promotion:
  - `F5` (Plimpton 322): verify all 15 rows × 4 columns directly against Eleanor Robson, *"Neither Sherlock Holmes nor Babylon: A Reassessment of Plimpton 322"*, *Historia Mathematica* 28 (2001), Table 1 / Columbia RBML high-resolution plates (`Plimpton 322` obverse). Do not promote Row 2 diagonal (`3,12,1` vs `1,20,25`) or any slip tally past `PROVISIONAL_RECALLED` until byte-checked against the transliteration.
  - `F6` (Jing Fang 53rd pitch): verify the transmitted value `176,776` AND test the four held-out predictions — step `29` (`90,816`), step `52` (`132,582`), step `56` (`104,756`), step `57` (`139,675`) — directly against the digitized *Hou Han shu* (後漢書・律曆志上, Chinese Wikisource `後漢書/卷091` or Academia Sinica Scripta Sinica) before submitting to Law 2b.
- **Lines 72–74 & 166 (`F2` Āryabhaṭa table & Hayashi 1997):** Retain the `0.7022..0.7205` threshold window strictly as `CONDITIONAL_PENDING_HAYASHI_1997`: obtain Takao Hayashi (1997), *"Āryabhaṭa's Rule and Table for Sine-Differences"*, *Historia Mathematica* 24(4):396–406 (`zbMATH 1121604`). If Hayashi's successive-approximation reading regenerates all 24 entries directly from the verse, supersede the threshold account. Also annotate line 12 & line 138 (`F2_aryabhata_rule`) to distinguish `138` synthetic algebraic-identity test points from empirical manuscript constraints.

---

## Patch 2 — `Foundation-0/incentre-lattices#114` (`0e425763`) × `#113` (`e18db9dc`)

### Gap 2A: CI Blind Spot (`studies/` Never Executed)
`Makefile:19-31` runs only `results/*` and `tools/*`; `.github/workflows/verify.yml:21-60` calls `make verify`, so both `#114` (`studies/nine-chapters-and-tangent-spheres/`) and `#113` (`studies/silver_polytope/`) are completely invisible to CI despite `3/3 SUCCESS`.

**Concrete patch to `Makefile` (after line 20 and lines 27–33):**
```diff
-FAST = verify-certificates-tests verify-rigidity verify-radius-ratio verify-cab6 verify-fold2d verify-fold-tests verify-fold-continuous
+FAST = verify-certificates-tests verify-studies verify-rigidity verify-radius-ratio verify-cab6 verify-fold2d verify-fold-tests verify-fold-continuous
```
```makefile
verify-studies:
	cd studies/nine-chapters-and-tangent-spheres && \
		$(PY) -I -B historical_checks.py --check && \
		$(PY) -I -O -B historical_checks.py --check && \
		$(PY) -I -B -W error historical_checks.py --check && \
		$(PY) -I -B test_historical_checks.py && \
		$(PY) -I -O -B test_historical_checks.py && \
		$(PY) -I -B -W error test_historical_checks.py
```
And add a sibling check in `.github/workflows/verify.yml` (or `.github/workflows/verify-studies.yml`) verifying `git diff --exit-code -- studies/` after `make verify-studies`.

### Gap 2B: Exact Drop-In Integration with `#113` (`OrderedFieldQ2`) & Pure-`Init` Lean Lift
PR `#114` (`studies/nine-chapters-and-tangent-spheres/historical_checks.py:104, 308-334, 397-430`) computes the exact same $\mathbb{Q}(\sqrt{2})$ invariants as PR `#113` (`studies/silver_polytope/lean/SilverPolytope/OrderedFieldQ2.lean` & `SilverFarkasPolytope.lean`) with zero file overlap:

| `#114` Python Symbol (`historical_checks.py`) | `#113` Lean Symbol (`SilverPolytope`) | This Study's Literal-`[]` Lean Theorem (`Hist0riaAB/NineChaptersQ2.lean`) |
|---|---|---|
| `Qs2(2, -1)` (`t_star`, L308–330) | `qsApexC` | `qsApexC_minpoly` (`t*^2 - 4t* + 2 = 0`), `silver_ratio_strict_order` |
| `Qs2(-1, 1)` (`radius`, L309) | `qsSilverR` | `qsSilverR_minpoly`, `nine_chapters_diagonal_triangle_silver` |
| `Qs2(-1/2, 1/2)` (`CaB6` half-star) | `qsHalfStar` | `nine_chapters_diagonal_triangle_silver` (`2 * qsHalfStar == qsSilverR`) |
| `2ab/(a+b+c) == a+b-c` (315 triples) | *(absent)* | `nine_chapters_9_16_witness`, `nine_chapters_incircle_universal` (universal `∀ a b c`) |
| `tangent_relation_defect(n)` (L397–430) | *(absent)* | `tangent_sphere_descartes_reduction`, `tangent_sphere_qs2_reduction`, `tangent_sphere_strictly_below_silver_int` (universal `∀ n ≥ 1`) |

**Drop-in patch:** Add `studies/nine-chapters-and-tangent-spheres/lean/` (or import `SilverPolytope.OrderedFieldQ2` once `#113` merges) incorporating `Hist0riaAB/NineChaptersQ2.lean` (`43` literal-`[]` theorems) plus `VerifyAxioms.lean` and `aletheia mutate --guards req` on `historical_checks.py`.

---

## Patch 3 — `Foundation-0/bayt-al-hikma#27` (`e9459d12`) × `#26` (`090f9112`)

### Gap 3A: Exact Drop-In Integration with `#26` (`IntRingNorm`) & Universal Lean Lift
PR `#27` (`studies/kashi-polygon-acceleration/`, 6 files) and PR `#26` (26 files, `studies/c1_c2_hurwitz_tusi/` + 3 `VerifyAxioms.lean` upgrades) have **0 overlapping file paths** and merge cleanly in either order. However, `#27` currently verifies `seki_rule_q` and `liu_hui_rule_q` (`kashi_acceleration_oracle.py:244-265`) only over finite test grids (`20` limit cases + `45` coincidence cases).

**Drop-in Lean lift (`Hist0riaAB/PolygonAcceleration.lean`, `18` literal-`[]` theorems over `#26`'s `IntRingNorm`):**
- `liu_hui_doubling_algebraic_identity` & `liu_hui_rationalized_step_identity`: universal algebraic proof that `s_{2n}^2 = s_n^2 / (2 + 2g/R)` matches `s_n^2/4 + (R - g)^2` with zero cancellation.
- `liu_hui_one_third_elim_int` & `liu_hui_one_third_elim_qfrac`: universal elimination of any `1/4`-decaying error term.
- `seki_aitken_exact_elim_int`, `seki_aitken_denom_ne_zero`, `seki_aitken_exact_elim_qfrac`: universal rational cancellation of `c * r^k` for ALL `L, e, r` (`e ≠ 0, r ≠ 1`).
- `seki_eq_liu_hui_iff_quarter`: universal factorization `3 * Seki_num - LH_num = (4(c - b) - (b - a))(c - b)`, proving Seki agrees with Liu Hui's `1/3` rule iff `(c - b)/(b - a) = 1/4` (or `c = b`).
- `kashi_pow16_eq_pow4_sq`, `kashi_error_bound_k27_decimal_jump`, `kashi_crossover_exact_k13`: exact kernel-checked `k = 13` (`49,152` sides) vs `k = 12` (`24,576` sides) crossover against raw `k = 27` (`805,306,368` sides), clarifying that in terms of the terminal side count `n_k = 6 · 2^k`, the leading errors are `π^3/(3 n_k^2)` (raw), `π^5/(15 n_k^4)` (Liu Hui), and `4π^5/(15 n_k^4)` (Seki), whereas `π^5/(240 n^4)` / `π^5/(960 n^4)` use the half-side count `n_{k-1} = n_k / 2`.
- `tusi_cubic_invariant_identity`, `tusi_cubic_max_bound`, `tusi_cubic_depressed_discriminant`, `tusi_cubic_no_nonneg_root_when_disc_neg`: lifts `hist0ria#1` W12 (Sharaf al-Dīn al-Ṭūsī) directly beside `#26`'s `HeritageExactOperators`.

---

## Patch 4 — `Foundation-0/cave-expedition#38` (`d7f305d2`) × `holoemit` `FWHT`/`U_64`

### Gap 4A: Close `NOT_SHOWN` Mutation Gap (`175` Sites)
`symbiosis/historical-operators/POST_AFFINE_CLASS_REPORT.md:87, 99-102` explicitly flags `aletheia mutate` across `175` sites as `NOT_SHOWN` (only 1 site killed by hand due to ~35s/site serial cost).

**Concrete patch to `.github/workflows/verify.yml` (inside `post-affine-class` job, after line 107):**
1. Add a fast unit-test target (`test_post_affine_class_r5.py --fast` or split P1/P2/P3 fixture caching) AND enable parallel workers (`--workers 4`) in `aletheia mutate` (supported by `aletheia-s168-velocity-engine`):
```yaml
      - name: Mutation gate on verify_post_affine_class.py (175 sites, parallel)
        run: |
          set -euo pipefail
          python3 -m pip install --no-deps "git+https://github.com/Foundation-0/aletheia@5fd1a241a83ad3c151265bd2039a204055e71f4b"
          python3 -B -m aletheia mutate symbiosis/historical-operators/verify_post_affine_class.py \
            --work-root symbiosis/historical-operators \
            --guards require_ok \
            --max-mutants 0 \
            --workers 4 \
            --test-cmd "python3 -I -B test_post_affine_class_r5.py"
```
(If serial `test_post_affine_class_r5.py` runs ~35s because it recomputes all 65,535 2-input subsets inside each test case, memoize the immutable Post-closure lookup table once per test process in `setUpClass`, dropping per-mutant runtime from ~35s to ~2s -> ~90s total with `--workers 4`!)

### Gap 4B: `SOP-22` Forward Unlock — Bamana `RM(1,4)` ↔ `FWHT_16` / `U_64` Spectral Duality
`cave-expedition#38` already binds to `bamana_rm14_orth_a16_verified` in `verify_historical_operators.py`. Attach `Hist0riaAB/BamanaWalshDuality.lean` (`16` literal-`[]` theorems) proving the **Law 5 exact operator duality**:
- **Spectral Characterization (`rm14_iff_walsh_peak_16`):** `f ∈ RM(1,4) ↔ ∃ u ∈ GF(2)^4, |W_f(u)| = 16`, with universal Parseval `∑_u W_f(u)^2 = 256` (`walsh16_parseval_bool`) and exact equivalence between the 4-stage XOR-butterfly PTX kernel (`fwht16Butterfly`) and Sylvester matrix-vector product (`fwht16_butterfly_eq_matvec`).
- **Anti-Affine Dual (`bent_4`):** `bent_4(x) = (x_0 ∧ x_1) ⊕ (x_2 ∧ x_3)` has exact flat Walsh spectrum `|W_{bent4}(u)| = 4` (`bent4_flat_spectrum`), is strictly non-affine (`bent4_not_in_rm14`), and lies at maximal Hamming distance `d_H ∈ {6, 10}` from every Bamana codeword (`bent4_hamming_distance_rm14`).
- **Kronecker Silicon Bridge (`u64_kronecker_parseval`):** `U_64 = H_4 ⊗ H_16` lifts the 16-point Bamana Walsh operator directly into the 2-warp `holoemit` `U_64` PTX kernel with exact Parseval conservation `‖U_64 v‖^2 = 64 ‖v‖^2` and zero numerology.

---

## Patch 5 — `Foundation-0/math0#77` (`e67f6a4e`)

### Gap 5A: Add `aletheia mutate` to `.github/workflows/hipparchus-schroeder-ci.yml`
Lines `75–95` of `.github/workflows/hipparchus-schroeder-ci.yml` verify `3x -I` parity and AST hygiene (`0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s) but do not execute `aletheia mutate`. Add:
```yaml
      - name: R5 Mutation Gate (aletheia mutate)
        if: matrix.python-version == '3.12'
        run: |
          set -euo pipefail
          python3 -m pip install --no-deps "git+https://github.com/Foundation-0/aletheia@5fd1a241a83ad3c151265bd2039a204055e71f4b"
          python3 -B -m aletheia mutate studies/hipparchus-schroeder-instance/hipparchus_schroeder_verify.py \
            --work-root studies/hipparchus-schroeder-instance \
            --guards require \
            --max-mutants 0 \
            --workers 4 \
            --test-cmd "python3 -I -B test_hipparchus_schroeder.py"
```

### Gap 5B: Pure-`Init` Lean `4.36.0` `s(9) = 103,049` Certificate
`math0#77` currently adds zero `.lean` files, relying on `lean/Math0/Frontier/OEIS/A281000.lean` for Statement (1) without a Lean certificate instantiating `s(9) = 103,049` or the 6-count agreement. Attach `Hist0riaAB/HipparchusLaw2b.lean` (`schroeder_values_0_to_10`, `schroeder_three_term_recurrence_exact`, `hipparchus_a281000_antidiagonal_table`, `hipparchus_six_counts_agree_103049`, `plutarch_310952_honest_non_uniqueness` — all literal `[]` axioms, `leanchecker --fresh RC=0`). Keep the existing honest README disclosure that `one_letter_neighbours` models alphabetic Greek numerals whereas Perseus prints both numbers in prose words.

---

## Patch 6 — `Foundation-0/aletheia#145` (`a43eba83`)

### Gap 6A: Fix Stale Commit Pin in `evidence/EXTERNAL_EVIDENCE.md:25`
Line 25 currently pins `Foundation-0/hist0ria` PR `#1` at `f5704fc`, whereas PR `#1` HEAD advanced to `ca267752` (only `README.md` changed; `verify_transformed_fits.py` SHA-256 `64d1c842c5de24eeac7c5030ef78a9bbbd25ab41b6a97e9ab37ff5bf459d9143` is unchanged):

```diff
-| `verify_transformed_fits.py` and its Law 2b records, cited by the history-of-science domain pack | Foundation-0/hist0ria | PR-only | `f5704fc`, read 2026-12-03 | `excavations/transformed-fits/` on PR 1, branch `excavation/other-houses-and-transformed-fits` | `64d1c842c5de24eeac7c5030ef78a9bbbd25ab41b6a97e9ab37ff5bf459d9143` (verifier) |
+| `verify_transformed_fits.py` and its Law 2b records, cited by the history-of-science domain pack | Foundation-0/hist0ria | PR-only | `ca267752`, read 2026-12-04 | `excavations/transformed-fits/` on PR 1, branch `excavation/other-houses-and-transformed-fits` | `64d1c842c5de24eeac7c5030ef78a9bbbd25ab41b6a97e9ab37ff5bf459d9143` (verifier) |
```
(Update `PR-only` -> `main` once `hist0ria#1` is merged.)

### Gap 6B: Codify the A→B Two-Phase Historical Excavation Protocol
Append a dedicated **"Two-Phase A→B Escalation Ladder"** section to `domains/history-of-science-and-transmitted-sources.md` (full text in `AB_HISTORICAL_EXCAVATION_PROTOCOL.md`) codifying:
1. **Phase A (Discovery & Native Excavation):** `OWN_TERMS_FIRST` primary-edition capture -> exact `int`/`Fraction`/`isqrt` verifier (`0` floats, `0` bare `assert`s) -> paired Law 2b rescue-vs-refusal (`G0–G3`, held-out constraint accounting, `N >= 10` null panel) -> hub-and-spoke routing to domain repositories.
2. **Phase B (Hardening, Formal Lift & Forward Unlock):** Primary-source elimination of all `Recalled` inputs (Law 4) -> Pure-`Init` Lean `4.36.0` universal lift (`0` `Classical.choice`, `FullEnvAudit`, `leanchecker --fresh RC=0`) -> `100%` `aletheia mutate --guards` gate + `3x -I` CI parity -> blinded multi-architecture adversarial audit (`SOP-11`) -> `SOP-22` forward operator unlock (`RM(1,4) ↔ FWHT_16/U_64`, `OrderedFieldQ2`, `IntRingNorm`) with zero numerology.
