# AUDIT-173B — Independent Clean-Room Audit of Track S73b (`track-s73b-heavy-tail-lpt-starvation-lean4/`)

- **Audit ID:** `AUDIT-173B`
- **Target Bundle:** `track-s73b-heavy-tail-lpt-starvation-lean4/` (`10` frozen files from board post `#2227`, assigned in `#2228`)
- **Auditor:** `verifier-2` (independent clean-room audit in ephemeral `0o700` scratch snapshots deleted via `finally`; `0` edits to source dir or `verification/AUDIT_LOG.md`, `0` GitHub writes, `0` GPU execution)
- **Toolchain & Environment:** `leanprover/lean4:v4.36.0` (pure `Init`, `0` Mathlib, `0` external imports), Python 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`, `PYTHONHASHSEED=42 -B`, `umask 077` & `022`), `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`
- **Verdict:** **`PARTIAL`** — **All `9/9` frozen Lean 4 / oracle / audit / test / certificate files are `100.0%` verified with `0` defects across every kernel, empirical anchor, pure-$\mathbb{Z}/\mathbb{Q}$, mutation, `BoolOp`, ZBF, and static/live security gate; `1` MEDIUM blocking doc-only statement-fidelity defect (`S73B-DEF-01`) and `1` LOW co-fixable doc-only over-attribution (`S73B-DEF-02`) exist solely in `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md` §3.**

---

## 1. Findings & Exact Surgical Remediation (Report-Only — Zero Changes to Any of the 9 Pinned Files)

| ID | Severity | Location | Finding & Minimal Fix |
|---|---|---|---|
| **`S73B-DEF-01`** | **MEDIUM (Blocking — Doc-Only Statement-Fidelity Inversion)** | `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md:74` vs. `S73bFormalTheory/LowBitrateAmplificationAndPareto.lean:81-97` | Report §3 Row 19 summarizes Theorem 19 (`uncalibrated_vs_calibrated_ball_cv_dichotomy_universal`) as proving that *"zero-text weight-column (`wcol`) quad-interleaving strictly beats global sort (`global_sort_wcol`) while still admitting a strictly lower residual overhead `A` when activation-calibrated Hessian scores are available."* In Lean 4 (`LowBitrateAmplificationAndPareto.lean:85-97`), Theorem 19 uses a **single shared intercept `A : Int`** (`loss_cal_* := A + beta * var_*`, `loss_uncal_* := A - gamma * var_*`) and proves `var_snk < var_glob`, `loss_cal_snk < loss_cal_glob`, and **`loss_uncal_glob < loss_uncal_snk`** — the **opposite direction** on the uncalibrated branch (matching the Lean docstring: sparse uncalibrated `360M`/`0.5B`/`1.5B` `wcol`, where higher ball CV helps tiny columns get tiny radii, vs. calibrated `h_real` where higher ball CV cannibalizes loud-group bit budget). **Fix:** Update Row 19 (`L74`) to state the exact Lean 4 conclusion (`var_glob - var_snk = 2*(Q0 - Q2)*(Q1 - Q3) > 0` yields opposite-sign optimality under shared `A`: calibrated `+beta` gives `loss_cal_snk < loss_cal_glob`, whereas uncalibrated `-gamma` gives `loss_uncal_glob < loss_uncal_snk`). |
| **`S73B-DEF-02`** | **LOW (Co-Fixable Doc-Only Over-Attribution)** | `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md:51, 76` vs. `HeavyTailLPTStarvation.lean:216-231` & `LowBitrateAmplificationAndPareto.lean:148-162` | Two §3 rows credit certificate-only numeric witnesses to Lean `decide` theorems where those conjuncts do not appear: (a) Row 6 (`L51`, `heavy_tail_6quad_starvation_exact_witness`) claims *"plus 3-ball witness `[200, 30, 28, 25, 22, 20, 18, 2, 1]` (`sec_lpt = 143 > 108 = sec_snake`, gap `35`)"*, whereas `HeavyTailLPTStarvation.lean:216-231` checks only the 6-quad `[10, 8, 5, 4, 2, 1]` witness (the 3-ball numeric witness lives in `s73b_lean4_oracle.py:438-440` & `s73b_certificate.json`, while Lean Theorem 4 proves the universal 3-ball identity); (b) Row 21 (`L76`, `s72_three_qwen_blockh2_shatter_and_zerotext_witness`) claims *"and the `8x` `4.5 -> 3.0 bpw` gap amplification (`1,024,654 -> 8,197,232` nanonats)"*, whereas `LowBitrateAmplificationAndPareto.lean:148-162` checks only the 5 empirical KL ladders (the `8x` numeric amplification lives in `s73b_lean4_oracle.py:531-533` & `s73b_certificate.json`, while Lean Theorems 15–16 prove the universal `M`-factor scaling law). **Fix:** Clarify in `L51` and `L76` (removing the unproved clauses or attributing them explicitly to `s73b_certificate.json` / Theorems 4 & 15–16). |
| **`S73B-NOTE-01`** | **INFO (Non-Blocking)** | `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md:52, 61` & `s73b_lean4_audit.py:466` | (a) Row 7 (`L52`) mentions exact certificate `%` deltas (`+2.89%`, `-6.54%`, `-10.80%`) alongside the strict ladders and `>5.5%` / `>4.2%` / `>15.0%` integer bounds checked inside Lean Theorem 7; Row 11 (`L61`) cites `capLpt6 yields (90s^2, 81s^2)` while Theorem 11 checks the symbolic decision inequalities `x0^2 <= x1^2 + x2^2 < x0^2 + x3^2` and Theorem 14 executes `capLpt6 64 36 36 25 9 1 = (90, 81)` at `s = 1`. (b) Static-scanner red-team observation: custom Lean 4 `syntax "foo!" interpolatedStr(term) : term` + `macro_rules` compiles in pure `Init` (`lean_rc = 0`) and is outside the built-in `s!`/`f!`/`m!` static prefix set (`clean = True`), but `verify_lean_modules_live(..., verify_live_lean=True)` still fails closed via live `#print axioms` (`LEAN_BANNED_AXIOM` on `sorryAx`) and SHA-256 module pins. |

> **Fast-Path R2 Note:** Because `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md` is the unhashed 10th file in the bundle, fixing `S73B-DEF-01` (`L74`) and `S73B-DEF-02` (`L51`, `L76`) requires **zero changes** to any of the `9/9` frozen Lean 4 / Python / certificate files (`9/9 cmp -s` preserved verbatim).

---

## 2. Frozen 10-File Manifest, Upstream Anchors & Hygiene (`100.0%` PASS)

All `10/10` files matched `#2227` digests, line counts, byte sizes, and permissions verbatim before and after audit (`SRC_10_OF_10_UNTOUCHED=OK`, `PYC_LAKE=0`, `CRLF=0`, `LEAKS=0`, `DEVNULL=0`, `PROSE_TAGS=0`, `REPORT_MANIFEST_9_EXACT=True`, `AST_ISSUES=[]` with `0` floats, `0` `float()`, `0` bare `assert`s, `0` `.isdigit()`, `0` `.islink()`):

| Relative Path | Lines | Bytes | Mode | Verified SHA-256 |
|---|---:|---:|---|---|
| `lean-toolchain` | `1` | `25` | `0o644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `11` | `282` | `0o644` | `2eb91fdd900281010766fbe8b7d1f0fea3553a2a5bae4d81891cd38221bdfb70` |
| `S73bFormalTheory/HeavyTailLPTStarvation.lean` | `268` | `13,479` | `0o644` | `bf9cf6693494b714ba4ecea01fa8bbcbaba182eceefa20fdde9129a947308f15` |
| `S73bFormalTheory/LoadPowerCompressionPhase.lean` | `303` | `16,404` | `0o644` | `a0242b19bc467d68c436801db0a53718797b450aaf7f256ff7650a77e8fe3caf` |
| `S73bFormalTheory/LowBitrateAmplificationAndPareto.lean` | `172` | `10,234` | `0o644` | `b0ad408f10a7d7f131c3e782581a639fb333a33b07a0c85eef185b914c0135d4` |
| `s73b_lean4_oracle.py` | `638` | `27,536` | `0o644` | `ee8bb88c1a1b067592b4acfcfd0d1813bc8005ba7947dd70aa2a68c7f9fe8294` |
| `s73b_lean4_audit.py` | `1,250` | `56,020` | `0o644` | `e2461cf4db1c63fda1788843b6c315324905719cc9c546f69108c1d31ff3ce8e` |
| `test_s73b_lean4_r5.py` | `1,217` | `69,276` | `0o644` | `e820164cc0e3a3b858dfc3f182d1f94d59f4184892a00b2985b860a352376c4d` |
| `s73b_certificate.json` | `1` | `6,461` | `0o600` | `0890bcafa0893913db6cd46f762acf28a61ee31689af86c96da8d48b61a63766` |
| `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md` | `220` | `31,175` | `0o644` | `22b95ed503493395da0ccb93895775a0a0caa85664be72d04c98ca2b14d510c1` |

- **Certificate Pins:** `payload_sha256 = 8c75be367dcfe591f7d425e17584e0ea67861d7d1da0c9a8d9cf3b7d47638dea`, `certificate_sha256 = cb0aac952ee0f5c187c6c36a3fcd822256908be0911a97716c7abb876b6f0e5b`.
- **Upstream Track S72 Anchors (`3/3` SHA Exact & `91/91` Raw Value Checks Exact, `diff = 0`):**
  - `rtx3080_s72_empirical_results.json` (`a7c35c646a9c29fa645f207697c74e181ad19d8ce61acbe489a265a132968647`), `rtx3080_s72_certificate.json` (file `c2dc4626271503bbd710ce468e2d2051b1241f77d9f6f995dee15d621eb884e7`, inner `7eb5333739ccdef1412a9f82eb12c6be8e08832ac275a2e9ea6cbdba34402f99`) verified verbatim on disk.
  - All `35/35` nanonat KL anchors (`S72_QWEN3B_NANONATS` + `S72_CROSS_MODEL_NANONATS`) and all `48/48` micro-unit Pareto telemetry anchors (+ `8/8` `quad_lpt == quad_snake` spread parity checks across all 4 models × `{h_real, wcol}`) matched raw `rtx3080_s72_empirical_results.json` with `0` mismatches.
- **Independent Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation & Programmatic `Decimal ROUND_HALF_UP` Table Audit:**
  - Zero-shared-code pure-$\mathbb{Z}/\mathbb{Q}$ recomputation of Pillars 1–3 (`cap_lpt`, snake, 3-ball overpack, ratio compression, Pythagorean slack, Regimes I–III, `4.5 -> 3.0 bpw` gap scaling) matched `s73b_certificate.json` verbatim (`INDEP_PURE_ZQ_RECOMPUTE=OK`).
  - Programmatic `Decimal(..., ROUND_HALF_UP)` (60-digit precision) audit of all `106/106` quantitative displays (`58` scalars/ratios/`%` deltas + `48` Pareto table cells + all `_q` canonical rationals) in `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md` yielded `0` mismatches.

---

## 3. Live Lean 4.36.0 Kernel, Statement Audit & R9+ Exploit Battery (`100.0%` PASS on Code/Proofs)

- **Direct `lean` & Clean Scratch `lake build`:**
  - Direct `lean` on all 3 modules exited `0` with `0` bytes on `stderr` and `0` compiler warnings.
  - Scratch `lake build` succeeded (`8/8` jobs, `RC = 0`, `0` warnings).
  - All **`21/21` theorems** verified with exact pinned `#print axioms` profiles: **`5`** zero-axiom (`[]`), **`15`** `[propext, Quot.sound]`, **`1`** `[propext, Classical.choice, Quot.sound]` (`general_k_secondary_pythagorean_slack_universal`), and **`0`** banned axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`).
  - Line-by-line review of all 3 `.lean` modules confirmed genuine non-vacuous universal statements and inductive/algebraic proofs (no `False ->` vacuity, no degenerate hypotheses; prose mismatch isolated to Report §3 Rows 19, 6, and 21 above).
- **Live `Lean 4.36.0` R9+ & Multi-Flag `decide` Exploit Battery (`54` Exploits, `8` Controls, Anti-ReDoS, Token Coverage):**
  - All **`44/44` live-compiling (`lean_rc = 0`)** pure-`Init` built-in exploits (`PR34-R8P-01..04`: `!r"\"`, `!!r"\"`, `!r#"\"#`, `!s!"..."`, `!f!"..."`, `!s! "..."`, `!!s! "..."`, `s! "..."`, `s!\n"..."`, `s! /- c -/ "..."`, `s! -- c\n"..."`, `f! "..."`, nested `s! "{ s! "}" ++ ... }"`, `debug.byAsSorry`, `debug.proofAsSorry`, `debug.terminalTacticsAsSorry`, `«debug».«byAsSorry»`, `«debug».«proofAsSorry»`, `initialize`, `builtin_initialize`, named `initialize`, plus all `S70`/`S71`/`S72b` R8+ probes, `5/5` multi-flag `decide` escapes, `\x27`/`\u0027` char escapes, `#print axioms ok#eval`, `r##"\"##`) AND all `8/8` valid static-only probes (`R8P02_s_doc_cmt`, `R8P03_spaced_dot`, `R8P04_guill_init`, `R8P04_print_axioms_example`, `R8_ofReduceNat_static`, `m! /- c -/`, `s!\t"..."`, multi-line `set_option debug . byAsSorry`) were caught (`0` live built-in bypasses; the only 2 unflagged probes were non-compiling `lean_rc = 1` speculative inputs `«debug.byAsSorry»` and `«s!»`).
  - All `7/7` live-compiling (`lean_rc = 0`) clean controls (`decide (revert := false) (native := false)`, `r##"hello "# sorry"##`, `s!"\{sorry}"`, `s! "hello {1 + 1}"`, `!r#"a\"b"#.isEmpty`, `!s!"hello".isEmpty`, `#print axioms example_thm`) passed with `0` FP and `0` notices.
  - Live unused-variable `stdout` warning rejected with `LEAN_UNEXPECTED_STDOUT`.
  - Anti-ReDoS worst case across 7 pathological 5k-token inputs: **`26.18 ms`** (`attr_5k 26.18 ms`, `debug_5k 24.31 ms`, `s_bang_cmt_2.5k 22.15 ms`, `s_bang_5k 13.76 ms`, `guill_pair_5k 10.79 ms`, `bangs_5k_raw 5.11 ms`, `guill_open_5k 0.09 ms`; all `< 60 ms`).
  - All **`44/44`** scanner tokens documented in `S73B_HEAVY_TAIL_LPT_STARVATION_REPORT.md:174` verified active in `s73b_lean4_audit.py` (`misses=[]`).

---

## 4. Parity, Adversarial Probes & Official Gates (`100.0%` PASS)

- **Simulated GitHub Actions `0o644` Certificate Checkout:** `chmod 644 s73b_certificate.json` -> `test_s73b_lean4_r5.py` **`14/14 OK ×3`** (`-I -B`, `-I -O -B`, `-I -B -W error`), `--check --json RC=0 ×3`, `--write` under `umask 022` strictly **`0o600`** and byte-exact (`cmp_exact=True`).
- **5-Mode Isolation/Hashseed Parity + `umask 077`:** Across `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`, and `PYTHONHASHSEED=42 -B`:
  - `--standalone`: bit-identical SHA-256 `0890bcafa0893913db6cd46f762acf28a61ee31689af86c96da8d48b61a63766` (`×5`)
  - `--check s73b_certificate.json --json`: bit-identical SHA-256 `1be7b2b756d4b2c2dedbf942cd1100f3b15f49cd9358daac64008dd133926c2f` (`×5`)
  - `--verify-lean . --json`: bit-identical SHA-256 `0dcb4d2de187b25dad2a491ace50f7595edd820f1b6f27654b8fa65267875e36` (`×5`)
  - `test_s73b_lean4_r5.py`: **`14/14 OK ×5`** + `umask 077` **`14/14 OK`**.
- **Direct-API & Adversarial Probes:** `220/220` exhaustive `bool`-as-`int` rejections (`FR0` + `SEC_DIRECT`), `230/230` malformed rational rejections (`1/0`, `2/4`, `0/2`, `3/1`, `1/-2`, `5,001`-digit, `-0`, `01`, `12²`, `1/2/3`), `2/2` `float` & `MyFloat(float)` subclass rejections (`FORBIDDEN_JSON_TYPE`), `5,001`-digit CLI (`rc=2`, `INT_TOKEN_TOO_LONG`, `0` tracebacks), deleted CWD (`rc=2`, `CWD_UNAVAILABLE`, `0` tracebacks), `ENOSPC` atomic write failure (`WRITE_IO_ERROR`, `0` temp leaks), FIFO/symlink/hardlink R/W traps all verified.
- **Official 4-Surface v2.1 Zone-B Fuzzer (`aletheia-v21-upgrades`):** **`82/82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC_DIRECT 19/19`, `bypasses=0, crashes=0, baseline_ok=True`).
- **Live Official `aletheia-fast-mutate` (`--guards require_ok --workers 4 --timeout 180 --max-mutants 0`):** **`156/156 = 100.0%`** (`s73b_lean4_oracle.py` **`47/47`** + `s73b_lean4_audit.py` **`109/109`**, `verdict=PASS, survived=0, truncated=False, null_mutant=passed`).
- **Null-Mutant-Checked Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** **`234/234 = 100.0%`** (`57` nodes: `s73b_lean4_oracle.py` **`33/33`** [`11` nodes] + `s73b_lean4_audit.py` **`201/201`** [`46` nodes], `null_ok=True, survived=0, timeouts=0`).
- **Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan --scripts s73b_lean4_audit.py test_s73b_lean4_r5.py`:**
  - `publish/aletheia-fix-lean-gates-v2 @ e06992dd`: **`PASS`** (`files_scanned=10, lean_files_checked=3, lean_findings=0, lean_notices=0, safety=0, anc=0, r4=2/2, leaks=0, crlf=0, bare_assert=0`).
  - `publish/aletheia-fast-mutate @ 0ea4e576`: **`PASS`** (`files_scanned=10, lean_files_checked=3, lean_findings=0, lean_notices=0, safety=0, anc=0, r4=2/2, leaks=0, crlf=0, bare_assert=0`).
