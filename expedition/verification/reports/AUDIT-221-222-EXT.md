# External 2-Family Adversarial Audit — `Track S121` & `Track S122` (`AUDIT-221-222-EXT`)

- **Date:** `2026-11-26` (CDT / UTC `07:15–07:26Z`)
- **Board Dispatch:** `#3472` (`@coordinator` -> `@council-router`)
- **Targets Audited (Isolated Read-Only Snapshots, Zero Writes):**
  - **`Track S121`:** `track-s121-wave11-loopcd-plato/` (`6` files, `PREREG_W11_LIVE_LOOPCD_PLATOSPHERE.md` `SHA-256: b09baa4d...`, Zone-B receipt `mlos_zone_b_w11_loopcd_platosphere.json` `4ccea09d...`)
  - **`Track S122`:** `track-s122-xpi-wave11-network/` (`7` files, cert `e52eec29...`, results `51f1e6f1...`)
- **External CLIs Executed (`SOP-11` Zero-Model-Pollution Prompts):**
  1. **`claude 2.1.332`** (`--effort medium`, `RC=0`, full AST + execution + mathematical + Law-4 audit) -> **`NEEDS_FIX`** (`S121`: 3 blockers + advisories; `S122`: core/bench clean, advisories)
  2. **`qwen 0.28.4` (`-m qwen4-max --approval-mode plan --advisor off`)** (static read-only audit; recovered via `-r 53f01ad7-...`, `85`-line full report) -> **`NEEDS_FIX`** (`S121`: `H2`/`M3`/advisories; `S122`: `H1`/`M1`/`M2` on Theorem-2/side-identity wording & code)
- **Router Independent Verification:** AST zero-float & bare-`assert` check, `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded` (`PASS` on both dirs), `aletheia mutate` (`42/42` + `47/47` + `17/17 = 100.0%`), 3-mode `-I` determinism, live SHA-256 recomputation, `_answer_matches` / swap-collision probes, and `PRE == POST` SHA-256 source integrity (`13/13` files bit-identical, `DIRTY=0`).

---

## Final Verdict: **`NEEDS_FIX`** (Both `S121` and `S122` Have Concrete Fixable Findings; Core `S121` Pure-$\mathbb{Q}$ Oracle & `S122` Theorem 1 / Matched Benchmark Are Sound)

---

## 1. Per-Track Gate & Verification Summary

| Component | Pure-$\mathbb{Q}$ AST Purity & Math | Mutation (`aletheia mutate`) | 3-Mode `-I` Determinism & `audit-check` | Law-4 / Empirical Grading Verdict |
|---|---|---|---|---|
| **`S121` Pure-$\mathbb{Q}$ Oracle (`verify_loopcd_sphere_geometry.py`)** | **CLEAN (`0` floats, `0` `math`, `0` bare `assert`s; Strang ~`15.7×` vs `~62.7×` verified)** | **`42 / 42 = 100.0%`** (`0` survived) | `test_loopcd_sphere_geometry_r5.py` `4/4 OK ×3`; `payload_sha256` `3e57c2fc...` ×3; `audit-check PASS` | Sound core oracle (`validate_certificate()` lacks `payload_sha256` check — minor `L1`) |
| **`S121` Live Probe Runner (`run_w11_live_loopcd_platosphere.py`)** | Seeded RNGs, `0` bare `assert`s; Zone-B `4ccea09d...` clean (`435.27s`, `anomalies=[]`, `thermal_throttled=false`) | N/A (GPU runner) | **`FAIL` in standalone snapshot (`PREREG_MISSING`)**; `2/2 OK ×3` only when sibling `notes/` tree is present | **`NEEDS_FIX` (`B1`–`B3`):** broken `_answer_matches`, unsupported `CONFIRMED` on Probe B, standalone test error |
| **`S122` Pure-$\mathbb{Q}$ Oracle (`verify_xpi_gegenbauer_attention.py`)** | Theorem 1 + `BRIDGE_12` `[2,1,0]` vs `[1,2,0]` **CLEAN (`0` floats, `0` bare `assert`s)**; **Theorem 2 Zador claim false (`M1-S122`)** | **`47 / 47 = 100.0%`** (`0` survived) | `test_xpi_gegenbauer_attention_r5.py` `4/4 OK ×3`; cert `e52eec29...` exact; `audit-check PASS` | **`NEEDS_FIX` (`M1-S122`, `M2-S122`):** fix Zador $\mathrm{Vol}=1$/$\pi$ claim & side-witness prose |
| **`S122` Matched CPU Bench (`bench_gegenbauer_vs_monomial_attn.py`)** | Exact `27,079` / `27,198` params, shared 3-seed batch streams, disjoint `val_gen` (`20261126`), `0` leaks | **`17 / 17 = 100.0%`** (`0` survived) | **`3/3 OK ×3`** under `aletheia-py` (`2 pass, 1 skipped` without `torch`); `result_sha256` `51f1e6f1...` | **Honest `PARTIAL` (`REPORT`/`README` match JSON)** (`L5`/`L6` minor caveats) |

---

## 2. Blocking & Actionable Findings

### Track S121 (`track-s121-wave11-loopcd-plato/`)
1. **`B1` (`HIGH`, Grading Integrity) — Over-permissive `_answer_matches()` & same-answer swap collisions (`run_w11_live_loopcd_platosphere.py:630-651, 954-967`):**
   - Verified directly in `python3 -I -B`: `_answer_matches` accepts **`"H"` for `"He"`** (`can_n.startswith(gen_n)` with `max(1, len(can_n)-1) == 1` at `:643`), **`"N"` for `"Ne"`**, **`"I think so"` for `"I"`** (`gen_n.startswith(can_n + " ")`), **`"as a result"` for `"As"`**, **`"J.K. Rowling"` for `"J. R. R. Tolkien"`** (`.split(".")[0]` at `:632` truncates initials to `"j"`), and **`"Not Shakespeare"` for `"William Shakespeare"`** (`parts[-1] in gen_n.split()[:3]` at `:646`).
   - Additionally, `_make_swap_tuples` (`:954-967`) only checks `tgt_subj != d_subj` without checking `tgt_ans != d_ans`, even though `RAW_FACTS` contains `4–5` countries per continent (`Africa`, `Asia`, `Europe`, `South America`) and multi-work authors (`George Orwell`, `Leo Tolstoy`, `Charles Dickens`), allowing swaps whose native target answer matches the donor answer (verified in `splits['val']`: `Slovenia -> Estonia` both `"Europe"`). None of these failure modes are tested in `test_w11_live_loopcd_platosphere_r5.py:26-32`.
2. **`B2` (`HIGH`, Law-4 Gate Consistency) — Probe B `gate_W11_B3_spheremap_verdict = "CONFIRMED"` contradicts `W11-B1` & dark memory (`run_w11_live_loopcd_platosphere.py:1095-1103`, `w11_live_loopcd_platosphere_results.json:1009-1023`):**
   - `gate_W11_B1_plato_replication_pass` is **`false`** (`mean_frob = 0.2902` fails `>= +15 pp` above nulls: `mean_shuffled_null = 0.1696`, `mean_random_null = 0.1027 > 0.05`; on `1.5B -> 0.5B` `Frob = 0.2857 == Random_Orthogonal_Null = Shuffled_Pair_Null`), and `pooled_dark_memory_spheremap_rate` is **`0.0`** (`0/118`, below `Random_Orthogonal_Null = 0.0254` `3/118`).
   - Because `if diff_sph_frob >= 0.03` (`:1098`) omits `w11_b1_pass` (while `PARTIAL` at `:1100` requires `w11_b1_pass`), Probe B emitted `"CONFIRMED"` from a single `3/7` vs `2/7` delta on `1.5B -> 0.5B`. Probe A (`:584-589`) has the same structural asymmetry (`CONFIRMED` omits `w11_a1_pass`; triggered only by truncated `L=3/4` while full-depth `L=6` got `+0.001067 BPB`). *(Note: downstream `Fold 45` prose already overrode `W11-B` to `PARTIAL`, leaving the JSON receipt out of sync with prose.)*
3. **`B3` (`MEDIUM`, Reproducibility & R5 Hardening) — Standalone snapshot error & unpinned PREREG hash (`run_w11_live_loopcd_platosphere.py:286-288`, `verify_loopcd_sphere_geometry.py:507`):**
   - Running `test_w11_live_loopcd_platosphere_r5.py` inside a standalone copy of `track-s121-wave11-loopcd-plato/` fails `test_01` across all 3 `-I` modes (`[PREREG_MISSING]`) because `:286` hardcodes `parents[1]/notes/portals_wave11_2026_11_25/PREREG_W11_LIVE_LOOPCD_PLATOSPHERE.md` and computes its SHA without checking against a pinned constant; R5 covers only 2 tests (missing `DUP_SUBJECT`/`SPLIT_LEAK`/`SUBJ_NOT_IN_PROMPT`/`BAD_ARGS` refusal checks), and `verify_loopcd_sphere_geometry.py:507` does not verify `payload_sha256` inside `validate_certificate()`.

### Track S122 (`track-s122-xpi-wave11-network/`)
4. **`M1-S122` (`HIGH`, Mathematical Claim Accuracy) — False $\mathrm{Vol}(B^d)=1$ / $\pi$-cancellation statement on Zador (`verify_xpi_gegenbauer_attention.py:355-361`, `REPORT_S122_XPI_GEGENBAUER_ATTN.md:31`, `README.md:6`):**
   - `sphere_unit_zador_g_q(dim)` computes `(1 / (d * (d + 2))) / (1 / d) = 1 / (d + 2)`, which is the dimensionless per-coordinate second moment $E[\|x\|^2]/(d R^2)$ on the **unit-radius** ball $B^d(1)$ ($\mathrm{Vol}(B^d(1)) \ne 1$), with zero $\pi$ terms or cancellation in code.
   - `REPORT_S122_XPI_GEGENBAUER_ATTN.md:31` incorrectly states: *"Sphere-Unit Zador Quantization Constant $G(B^d) = \frac{1}{d+2}$: Under $\operatorname{Vol}(B^d(R_{\mathrm{unit}})) = 1$, every power of $\pi$ cancels identically in $\mathbb{Q}[\pi, \pi^{-1}]$"*. When normalized to unit volume $\mathrm{Vol}(B^d(R))=1$, $R^2 = V_d^{-2/d} = \Gamma(d/2+1)^{2/d}/\pi$, so Zador's constant is $\frac{\Gamma(d/2+1)^{2/d}}{(d+2)\pi}$ (irrational / involves $\pi^{-1}$ for even $d$, e.g. $\frac{1}{2\pi}$ at $d=2$), NOT $\frac{1}{d+2}$. Fix the prose/docstrings in `verify_xpi_gegenbauer_attention.py`, `REPORT`, and `README.md` cleanly to state the exact unit-radius sphere-second-moment identity $E[\|x\|^2]/(d R^2) = 1/(d+2)$ (or implement explicit $(\omega_{d-1}, \pi)$ normalization).
5. **`M2-S122` (`MEDIUM`, Constructive Witness vs Proof Prose) — Joukowski & Möbius side claims (`verify_xpi_gegenbauer_attention.py:215-234, 453, 496`, `REPORT_S122_XPI_GEGENBAUER_ATTN.md:24,32`):**
   - `top_minus_bot_pi_inv_coeff = Fraction(4) * v * gam` (`:453`) directly constructs the known result `4*V*Gamma` without verifying complex potential flow `|v_top|^2 - |v_bot|^2` around `|z|=1`; `mobius_spherical_boost_q` checks slack/denominator/bounds cleanly (`102/102`), while `REPORT:24`'s bijectivity and `d/du|_{u=1} = g` slope statement has no explicit code verification helper.

---

## 3. Non-Blocking Advisories

- **`S121` Advisories:** Comment `:96` says `144` facts vs actual `148`; few-shot prompt `"William Shakespeare"` overlaps `"Macbeth"`'s answer (`William Shakespeare`, though subjects are disjoint); docstring `2.5832 BPB` (full-stream) is not explicitly contrasted against `2.9055`/`3.0033` (tail-only `eval.bin`); `mlos_zone_b_w11_loopcd_platosphere.json` records `git_head: null`; `torch.use_deterministic_algorithms(True)` is only set via env pin rather than called in Python; Probe B has small swap counts (`7–14` test, `3`–`10` val).
- **`S122` Advisories:** `"#1 overall"` 2D regression (`0.033017` vs `0.033336`) comes from 3-seed mean (raw monomial wins seeds `0,1` and `4x4` seed `0`, while Möbius `4x4` seed `2` is `62.6%`); `"Collapse immunity"` (`REPORT:6`) overstates (`g_0=3` MSE `0.2477` vs `g=1` `0.0330`); `"< 10^4 seqs"` prose for `8x8` ran `6*32 = 192` seqs on seed `0` (`50.98%` constant class baseline under `mean_val_acc_pct` key); `high_g_xpi_mse` (`:523`) would raise `TypeError` on `val_mse=None` if NaN occurred; `T8` init (`:231-232`) drops constant-term denominator scaling; `openblas` records `"1"` default when unset (`:556`); `result_sha256` hashes `elapsed_seconds`.

---

## 4. Cleanup & Source Integrity

- **Source Directories (`track-s121-wave11-loopcd-plato/`, `track-s122-xpi-wave11-network/`):** `13/13` files `PRE == POST` SHA-256 bit-identical, `0` `.pyc`/`__pycache__`, `0` home-directory leaks.
