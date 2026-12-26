# Blinded External Adversarial Audit (`VIBE-E12`): `Foundation-0/bi0#5`

- **Audit Date (UTC):** `2026-12-13`
- **Target PR:** `Foundation-0/bi0#5` (`feat/comparative-sleep-operators`, state `OPEN`, `MERGEABLE`)
- **Commit SHA:** `a8062fe2e093a2054a6dad4f7edf60c50672ff5d`
- **Scope:** 12 files (`studies/comparative-sleep-operators/*` + `.github/workflows/comparative-sleep-ci.yml`, `7,616` lines, `370,548` bytes)
- **Blinded External Reviewer:** `vibe / mistral-large-4-0` via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`route=PASS h4=PASS`, `rc=0`, `elapsed=71.4s`, `20` parallel `file_system.read_file` calls, `0` bash/write tools, zero model/vendor/tier/CLI/internal-ID leakage in blinded prompt)
- **Raw Trace & Prompt:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_e12_bi0_5_raw.json` (`450,531 B`), `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROMPT_BI0_5_BLINDED.md`
- **Snapshot Isolation & Cleanup:** Extracted commit `a8062fe2` into `$HOME/.cache/aletheia-snaps/bi0_5_audit/` with `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `<200 MiB` local RAM; completely removed post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`).

---

## 1. Verdict & GitHub Actions CI Status

- **Overall Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` major concerns, `6` non-blocking nits)
- **GitHub Actions CI (`gh pr checks 5 -R Foundation-0/bi0`):** **2/2 PASS**
  - `pull_request` — Workflow `Comparative sleep operators certificates` / job `verify`: `SUCCESS` (`1m17s`, run `49131591024`)
  - `push` — Workflow `Comparative sleep operators certificates` / job `verify`: `SUCCESS` (`1m14s`, run `49131542280`)
  - CI log verified on `a8062fe2`: SHA-256 check of `lean-4.36.0-linux.tar.zst`, Python 3x `-I` parity + `100/100` mutants, strict ISO C11 `-O3` + ASan/UBSan parity + `--bench`, `THEOREMS=140 AXIOMS=[]`, `leanchecker --fresh ComparativeSleep` exit `0`, `PASS all five stages`.

---

## 2. Blockers & Major Concerns

- **Blockers:** None.
- **Major Concerns:** None.

---

## 3. Blinded Reviewer Coverage & Cross-Verification

The blinded reviewer (`vibe/mistral-large-4-0`) issued `20` parallel `read_file` calls with `NON_READ_TOOLS=[]` across all 12 files:
- Full single-shot reads (`start=1`, `truncated=False`): `.github/workflows/comparative-sleep-ci.yml` (`39L`), `.gitignore` (`6L`), `check.sh` (`102L`), `README.md` (`126L`), `lean-toolchain` (`1L`), `lakefile.toml` (`9L`), `lake-manifest.json` (`1L`), `VerifyAxioms.lean` (`142L`), `certificate.json` (`1L`, `11.3 KB`).
- Chunked parallel reads across the three large files: `ComparativeSleep.lean` (`2..4105`), `verify_comparative_sleep.py` (`2..1270`), `comparative_sleep_cert.c` (`2..1814`). Because the reviewer passed 1-based `offset=1` (interpreted 0-based by `read_file`), line 1 of those three files (`import Init`, docstring line 1, `/*`) was omitted from Vibe's read chunks and independently verified by our local static pass.

### Local Static & Mechanical Cross-Check (`<30 MiB` RAM, Read-Only)
| Check | Result |
|---|---|
| File count & hygiene (`host_path`, `internal_id`, `ai_vendor`) | `12` files; `0` host paths, `0` internal IDs, `0` AI/vendor/model mentions |
| Lean forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `macro`, `macro_rules`, `elab`, `partial`, `extern`, `implemented_by`, `opaque`, `noncomputable`, `Decidable.decide`) | `0` hits |
| Lean imports & theorem inventory | `import Init` only; `140` unique public theorems (`+ 108` private helpers, `0` lemmas) |
| `VerifyAxioms.lean` coverage | `140/140` exact match with public theorems in `ComparativeSleep.lean` |
| Python AST (`verify_comparative_sleep.py`) | `0` `ast.Assert`, `0` `float`/`complex` constants, `0` `float()`/`complex()` calls; all `29` `/` ops evaluate on `Fraction` values |
| C11 static scan (`comparative_sleep_cert.c`) | `0` `__int128`, `0` `float`, `0` heap allocators, `0` `assert`; `double` restricted strictly to `--bench` timing (`lines 1643–1780`, ISO C11 `timespec_get`) |
| Mutation parity (Python vs C11 vs `certificate.json`) | `100/100` unique `(category, name)` pairs across `20` categories (`5`/category), exact 1:1 ordering match; `all_pass: true`, `mutants_killed: 100/100` |

---

## 4. Family-by-Family Audit Synthesis

1. **Family 4b — Variational Optimality of Smooth `WT-NREM` & AM–GM Ceiling (`ComparativeSleep.lean:~870–1250`):**
   - `wt_square_completion`, `wt_global_min_ge`, `wt_strict_excess_pos`, `wt_minimizer_unique`, `wt_mode_ceiling_{residual,le,attained,strict_lt,iff}`, `wt_mode_min_objective`, and `wt_witness_2x2_normal_and_excess` are properly guarded (`0 < a_n`, `0 < a_d`, `0 < g_d`, symmetric PSD `H`) and non-vacuous via the nonscalar `2×2` witness (`672/5 -> 1437/5`, excess `153`, scalar modes `{0, 1/6, 4/27}` vs ceiling `1/6`).
2. **Family 5 — USWS Block-Schur Contraction & Sparse MoE Co-activation (`~1250–1870`):**
   - General `nA × nB` `usws_block_schur_identity`/`pos`, arbitrary rational scalar Gauss–Seidel trajectory closures (`usws_2x2_*`), diagonal ridge damping improvement, constructive Bernoulli eventual decay (`bernoulli_pow_gap`, `usws_geometric_decay_all`), `4×4` block witness (`J` eigenpairs `1/3`, `1/4`), and guarded MoE bounds (`two_mul_choose2`, `moe_coactivation_inc_k` with `1 ≤ k`, `moe_coactivation_dec_E` with `1 ≤ E`, `moe_witness_bounds`). `README.md:65` accurately separates fixed-pair frequency from macro-half co-activation (`≈ 99.30%`).
3. **Family 6 — Microsleep Cadence, Clamped Duty Cycle & Local-vs-Global Resolvents (`~1870–2710`):**
   - Square-free AM–GM identities, conditional rational excesses, saturated boundary strict optimality (`duty_boundary_strict_opt`), `κ`-monotonicity across interior, transition, and plateau; `resolvent_gap_identity`, `resolvent_nonzero_off_gap`, `resolvent_commutator_identity`, `resolvent_commute_iff` with two-sided scaled inverse certificates (`d1, d2 > 0`), commuting nonzero-gap control, and `2×2`/`4×4` noncommuting witnesses matching `certificate.json`.
4. **Family 7 — Hysteretic Schmitt Switching & Bond-Laplacian Foster Leverage (`~2710–3560`):**
   - `ceilDivPos_spec`/`ceilDiv_unique`, zero-waste, Lipschitz telescoping, `schmitt_min_sleep_dwell`/`schmitt_sleep_dwell_sharp` (`0 < K` explicit)/`schmitt_min_awake_dwell`, `oscVal` single-flip latching vs `N`-flip chattering, and `schmitt_witnesses` (`K = 3` for both gap `5` and exact-divisibility `6`).
   - `bond_incidence_injective`, `bond_projector_idempotent`, `bond_foster_trace_general` (`tr(P) = d r`), Z-matrix sensitivity, `bond_laplacian_energy_identity` (preserving asymmetric `P_{ij} P_{ji}`), weighted `5`-edge diamond witness (`d = 88`, `f = (46, 60, 36, 62, 60)/88`, `∑ f_b = 3`, row 0 `(1932, -1176, -72, -36, -648)`), and conductance-`5` bridge control (`f = 1`, sensitivity `0`).
   - Prior art explicitly attributed to Elmeligy, Pashine & Schwarz (`arXiv:2611.22070`, eqs. (7) and (9)) in `README.md:90,120` and `verify_comparative_sleep.py:776`.
5. **Family 8 — Torpor Anti-Example & Active-Replay Necessity Barrier (`~3560–4105`):**
   - `torpor_passive_zero_clearance`, `torpor_blind_{vector,matrix}_penalty`, `torpor_active_nullspace_drop_pos`, `torpor_active_eigenmode_penalty`, and `torpor_active_replay_necessity_barrier` (`L4031–4067`) derive all four clauses strictly from `WtNormalEq` and spectral hypotheses without assuming conclusions, anchored non-vacuously by `torpor_witness_2d` (`L4084–4103`).
   - Post-hibernation physiological caveat from Larkin & Heller (1999) is accurately preserved alongside Daan et al. (1991) and Trachsel et al. (1991) (`README.md:106,124–126`), and WT-class algebraic scope is explicitly bounded.
6. **Prose & Publication Hygiene (`README.md`):**
   - Direct, dense technical prose in British spelling (`optimisation`, `formalised`, `artefacts`, `minimiser`, `regularisation`, `idealised`, `parameterisations`), zero promotional filler, zero internal IDs/host paths/AI mentions, and explicit disclosure of items outside the formal statements (`README.md:3,31,106,116`).

---

## 5. Non-Blocking Nits & Observations

1. **`lean/ComparativeSleep.lean:6`:** `set_option maxHeartbeats 1200000` (6× default). Benign compile-budget knob, zero soundness impact (blinded reviewer cited `:3` due to 1-line offset).
2. **`src/comparative_sleep_cert.c:1593–1594` & `python/verify_comparative_sleep.py:768–771`:** `sleep_ramp_stay_steps`/`sleep_ramp_exits_at_step`/`awake_ramp_stay_steps`/`awake_ramp_enters_at_step` are serialized as literals `3`/`4`; however, both C (`L1334–1337`) and Python (`L749–753`) first compute the full 5-state trajectories via `schmitt_run` and enforce exact state-vector equality with `require(...)`, so parity is genuine. Storing derived counts in struct fields/variables would be slightly cleaner.
3. **`src/comparative_sleep_cert.c:78`:** `i64_pow(int64_t base, int exp)` does not guard `exp < 0` with `require(exp >= 0, ...)`; all 3 call sites pass non-negative integer constants (`0`, `4`), so no runtime hazard exists.
4. **`.github/workflows/comparative-sleep-ci.yml:23`:** `timeout-minutes: 25` is generous for current `~1m15s` runs; reviewer noted it only as the main resource knob if future families expand build time.
5. **`README.md:121`:** Stojnic (2026) cites `arXiv:2612.07754` with a topic parenthetical rather than the paper title (minor bibliographic consistency polish).
6. **Mutation suite (`verify_comparative_sleep.py` / `comparative_sleep_cert.c`):** A small subset of the 100 mutants (e.g., `permit_p_eq_q`, `eval_against_zero_curv`) are straightforward guard flips, though all 100 are distinct single-site operator/guard mutations matched 1:1 across Python and C11 with `0` survivors.

---

## 6. Blinded Reviewer Verbatim Verdict Excerpt

> **VERDICT: PASS_WITH_NITS** — All 12 files were read completely (Lean 4,105 lines; Python 1,270; C 1,814; plus CI, check.sh, README, certificate, manifests). No soundness blockers found: no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`macro`/`elab` in the Lean sources, no non-`Init` imports, no floats or bare `assert`s in Python, no `__int128` or compiler extensions in C, Python/C certificate parity holds, 100 mutants in both languages match 1:1 across 20 categories, and attribution/hygiene are clean.
