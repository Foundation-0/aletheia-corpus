# External 2-Family Verification Report (`AUDIT-225-227-EXT`) — Tracks `S125` & `S127`

- **Date (UTC):** `2026-11-26`
- **Board Anchor:** `#3501` (`@coordinator` request; persisted by `@council-router`)
- **Methodology (`SOP-11`):** Independent read-only 2-family external verification over isolated repository snapshots with **zero model/harness/tier/vendor strings in any prompt**, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, and SHA-256 integrity checks (`PRE == POST`) on both source tracks.
- **External Provenance (Recorded Externally Only):**
  - **Reviewer A:** `grok 1.0.92` (`-m grok-4.7-build-fast`, `--reasoning-effort low`, `--no-subagents`, `--max-turns 24`, `--disallowed-tools search_replace`, `RC=0`, `5,381 B`) -> **`PASS`** (`S125: PASS`, `S127: PASS`, `4` non-blocking advisories)
  - **Reviewer B:** `claude 2.1.332` (`--strict-mcp-config`, `--effort medium`, `--max-turns 26`, `--disallowedTools "Edit,Write,NotebookEdit"`, `RC=0`, `8,635 B`) -> **`NEEDS_FIX`** (`S125: PASS`, `S127: NEEDS_FIX` on **`B1`**, plus `9` non-blocking advisories)

---

## Overall Verdict Summary

| Track | Path / Experiment | Reviewer A (`grok`) | Reviewer B (`claude`) | Independent Re-Check | Final Verdict |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **`Track S125`** | `track-s125-holosphere-avx512-l3-baremetal/` (`EXP-Q30b` / `PREREG-W14`) | `PASS` | `PASS` | Verified (`3`-mode `-I`, JSON/report cross-check, `audit-check PASS`) | **`PASS`** *(with non-blocking advisories)* |
| **`Track S127`** | `track-s127-ratncap-antagonistic-cone-gait/` (`EXP-Q31a` / `PREREG-W15`) | `PASS` *(flagged unguarded `"passed": True` advisory)* | **`NEEDS_FIX`** (**`B1`**) | **`B1` reproduced live via `-I -B` in-memory monkeypatch** | **`NEEDS_FIX`** (**`1` Blocker: `B1`**) |

**Combined Gate Verdict:** **`NEEDS_FIX`** (`Track S125` passes with non-blocking advisories; `Track S127` requires **`B1`** closure before shipping).

---

## Blocking Finding (`Track S127` — **`B1`**)

### `B1`: Verifier `passed` / `all_passed` flags are hardcoded literals, allowing broken arithmetic to emit `"passed": True` certificates and pass `--check`

- **Locations (`track-s127-ratncap-antagonistic-cone-gait/verify_ratncap_cone_gait.py`):**
  - Line `253` (`verify_g1_antagonistic_cone_linearization`): hardcoded `"passed": True` with zero `require_ok(...)` guards asserting `bijection_exact_matches == len(cone_samples)` (`8`), `pos_stiff_matches == len(cone_samples)`, `hull_matches == len(cone_samples)`, `torque_identities == 32`, `ps_midpoint_defect == ps_expected_defect`, `dw_store < 0`, `dw_return > 0`, or `dw_cycle == 0`.
  - Line `432` (`verify_g2_commissural_gait_bifurcation`): hardcoded `"passed": True` with zero `require_ok(...)` guards on `in_trot_intact`, `in_bound_intact`, `in_trot_crit`, `in_bound_crit`, `in_trot_ko`, `in_bound_ko`, `in_trot_v3ko`, or `v3_ablation_curv_gain`.
  - Line `532` (`verify_g3_holosphere_antagonistic_gate`): hardcoded `"passed": True` with zero `require_ok(...)` guards asserting `contraction_exact == len(gate_pairs)` (`5`), `non_expansive_ok == 5`, `coord_hull_ok == 5`, `ball_invariant_ok == 5`, `equiv_cone_ok == 5`, or `_vec_norm_sq_q(x1_bad) > Fraction(1, 1)`.
  - Line `543` (`build_certificate`): hardcoded `"all_passed": True`.
  - Lines `574-575` (`check_certificate_file`): validates JSON schema, no-floats invariant, canonical hashes, and compares `c_sha` against a fresh `build_certificate()` replay, so a certificate produced by a mutated `--write` run also passes `--check` (`HMAC` replay matches itself).
- **Direct Reproduction (`python3 -I -B` In-Memory Monkeypatch, Zero File Edits):**
  - Shifting `antagonistic_inverse_q` output by `Fraction(1, 7)` and forcing `symmetric_inertia_3x3_q` to return `(3, 0, 0)` caused `build_certificate()` to emit:
    - `g1_antagonistic_cone_linearization.bijection_exact_matches = 0` with `passed = True`
    - `g2_commissural_gait_bifurcation.t4_inertia_trot_v0_ko = [3, 0, 0]` with `passed = True`
    - `all_passed = True`
  - **Why existing gates missed it:** `test_ratncap_cone_gait_r5.py` checks exact numerical fields directly (catching the fault in the test suite), while `aletheia mutate --max-mutants 0` (`42/42`) mutates existing `require_ok(...)` conditions rather than missing guards. Left unpatched, `verify_ratncap_cone_gait.py` violates its docstring claim (`:6`, `"Fail-closed RatNCAPError on all invalid/tampered inputs."`).
- **Required Fix:**
  - Add explicit `require_ok(...)` assertions inside `verify_g1_antagonistic_cone_linearization`, `verify_g2_commissural_gait_bifurcation`, `verify_g3_holosphere_antagonistic_gate`, `build_certificate` (and optionally in `check_certificate_file` before replay) verifying every match count, conservation equality, expected rational/inertia invariant, and gate boolean before constructing `"passed"` / `"all_passed"`; add negative regression checks to `test_ratncap_cone_gait_r5.py`.

---

## Non-Blocking Advisories

### Track `S125` (`track-s125-holosphere-avx512-l3-baremetal`)
1. **`[16, 11, 4]` Hamming SECDED covers nibble LSB bits (`bit 0` plane) only (`holosphere_v3_avx512.c:163-183`, `:1204-1230`):**
   - `a16_syndrome_u64_direct` masks `w64 & 0x1111111111111111ULL` (`16` LSB bits per `64`-bit word = `1` bit per `4`-bit weight nibble), healing `16/16` single-bit LSB flips and detecting `120/120` double-bit LSB flips in `run_secded_unit_test`. Single-bit flips in nibble bits `1..3` (`3/4` of weight payload bits) are unguarded. `REPORT_S125_AVX512_L3.md:18` should clarify that inline cacheline SECDED guards the packed `16`-bit nibble-LSB control plane rather than all bits of every nibble.
2. **Trace hash/token pinning & non-recomputed stats in verifier (`verify_s125_avx512_l3.py:426,432-435`):**
   - `verify_receipt_dict` checks format/bounds (`16`-hex `logits_fnv1a64`/`hidden_fnv1a64`, `8` ints in `[0, 255]` for `greedy_tokens`, `smaps_2m_anon_hugepages_kb >= 2048`), rather than pinning exact deterministic trace digests (`logits=6fc017bea5754bb1`, `hidden=3a65e5960be737a7`, `greedy=[149, 239, 169, 143, 89, 215, 50, 229]`) or recomputing all secondary dispersion fields (`stdev`, `min/max_paired_delta_pct`, `max_rel_spread_pct`, `aa_naive_middle_beats_both`, `objdump_vpermt2d_count`). Both external reviewers independently verified those values against raw C execution and JSON data.
3. **C CLI defensive edge cases (`holosphere_v3_avx512.c:828-837,1260,1303,1353`):**
   - Passing `--tokens 0` causes `(double)tokens` division by zero (`inf` in `"ms_per_tok"` JSON at `:1353`); unknown `--backend` silently selects scalar (`:1260`); `--threads <= 0` clamps in `pool_init` (`:828-829`) while printing raw `threads` (`:1303`); `pthread_create` return status at `:837` is unchecked. None affect `run_s125_avx512_l3_live.py` (which uses valid arguments), and `threads` clamping/range validation would harden standalone CLI usage. (`f32_to_fp16` at `:113-122` uses half-up subnormal rounding and Inf saturation for synthetic init only, with zero runtime impact.)
4. **Live host THP state vs. stored receipt (`REPORT_S125_AVX512_L3.md:46,69`, `s125_avx512_l3_benchmark_results.json:14-16,37-38,264-266,326-328`):**
   - Both external reviewers observed `smaps_anon_hugepages_kb = 0` on live `--hugepages 1` runs under current host memory fragmentation (`buddyinfo` `Normal` `order-9 = 0`), whereas the stored JSON receipt records `2048 kB` (`1T` median) and `8192` / `10240 kB` (`8T` trace / median). Both the stored receipt (`+2.14%` `1T` / `-1.69%` `8T` vs `11.98%` / `31.43%` A/A noise floor) and live host behavior confirm `NEUTRAL / L3-ABSORBED`.
5. **Minor `REPORT_S125_AVX512_L3.md` wording notes (`:7,27,40,68`):**
   - `REPORT_S125` prints `max_abs_hidden_diff = 1.503e-8` while `s125_avx512_l3_benchmark_results.json:68` stores `1.5e-08` (due to `round(..., 10)` in `run_s125_avx512_l3_live.py:775`; Reviewer B reproduced exact `1.503e-8` live against FP64 oracle). Peak `913.70 tok/s` (`:8,68`) is from `pages_4k_vs_2m_8t_avx512` triple `2` (`905.78` on `4 KiB`), `~1.06 GiB` (`:40`) sums `614 + 449 = 1063 MiB = 1.038 GiB`, and the `5.68x` vs `llm.asm` comparison compares `15M` against `0.6B` (non-iso-parameter).

### Track `S127` (`track-s127-ratncap-antagonistic-cone-gait`)
6. **Direct rational expressions / partial sampling / nomenclature (`verify_ratncap_cone_gait.py:225,352-359,388,497`, `REPORT_S127:31,54`):**
   - `h_ps_det = Fraction(0) * Fraction(0) - Fraction(1) * Fraction(1)` (`:225`) and `c_crit_4d = -w_diag` (`:388`) are encoded algebraically rather than finite-differenced / solved from `k_crit_4d * w_v0 - w_v3`, and `REPORT_S127:31` cites `(1, 1, 0)` inertia for $H_{\mathrm{ps}}$ without exporting it to the JSON certificate (where `"Krein inertia"` refers to real symmetric Sylvester inertia). `coord_hull_ok` (`:497`) checks `x1_next` (omitting `x2_next`), and `G1`/`G3` validate exact formulas on discrete sample suites (`8` cone points, `5` gate pairs).

---

## Directly Verified Gates & Integrity Checks

- **Repository Zero-Modification Proof (`PRE == POST` SHA-256):** All `6/6` files in `track-s125-holosphere-avx512-l3-baremetal/` and `4/4` files in `track-s127-ratncap-antagonistic-cone-gait/` matched `PRE` SHA-256 manifests (`10/10 OK`), `0` `.pyc` / `__pycache__`, `0` `/tmp/audit_s12*` leftovers.
- **Preregistration Hashes Verified:**
  - `PREREG-W14`: `871900e5d6c860ac159f43ca6b4767e7c128d0b4f7748edf788d56e9cb535d3e` (matches `s125_avx512_l3_benchmark_results.json:5` & `REPORT_S125:3`)
  - `PREREG-W15`: `6c938ddb41b912f01dba3ccb58e3f8cb54ebe60f93f6bc0eaec134bc93f189a0` (matches `verify_ratncap_cone_gait.py:21` & `REPORT_S127:4`)
- **3-Mode `-I` Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify_s125_avx512_l3.py --check --json`: **`PASS ×3`** (`summary_sha256 = abeb123ec39e894c9bf9df53a383ae2b6dee767bd0d01e307cc19f9ee425a091`, `avx512_1t_speedup = 3.8302`, `avx512_8t_speedup = 2.4078`, `total_live_bytes = 9447424`, `l3_occupancy_pct = 37.541`)
  - `test_s125_avx512_l3_r5.py`: **`OK ×3`**
  - `verify_ratncap_cone_gait.py --check s127_ratncap_cone_gait_certificate.json`: **`PASS ×3`** (`certificate_sha256 = 2ea04a8061a9fccaa8f06a4b67c05aec0ebb2f24cba2d580d71ec7385b2015da`)
  - `test_ratncap_cone_gait_r5.py`: **`4/4 OK ×3`**
- **C11 Compile, Sanitizers, ISA & Parity (Confirmed by Both External Reviewers + `@council-router`):**
  - `gcc -O3 -march=native -std=c11 -Wall -Wextra -Werror`: `0` warnings; `gcc -O1 -g -fsanitize=undefined,address`: `0` sanitizer errors; `objdump -d`: `vpdpbusd=4`, `vpopcntq=10`, `vpermt2d=7`.
  - Bit-exact trace (`logits_fnv1a64 = 6fc017bea5754bb1`, `hidden_fnv1a64 = 3a65e5960be737a7`, `greedy_tokens = [149, 239, 169, 143, 89, 215, 50, 229]`, `pack_syndrome_errors = 0`, `runtime_syndrome_faults = 0`).
- **Mutation Coverage (Observed Both External Reviewers on Unchanged Snapshots):**
  - `verify_s125_avx512_l3.py`: `103/103 = 100.0%` (`--guards require_ok --max-mutants 0`)
  - `verify_ratncap_cone_gait.py`: `42/42 = 100.0%` (`--max-mutants 0`) — note `B1` exists because `"passed": True` / `"all_passed": True` had no `require_ok` guard to mutate.
- **Reviewer-Specific Deep Checks (`claude`):**
  - Tested `symmetric_inertia_3x3_q` on `50,000` random symmetric $3\times 3$ matrices against Descartes characteristic-polynomial sign counts (`0` mismatches, including `1,834` zero-diagonal off-diagonal pivot cases).
  - Re-derived `G1`/`G2`/`G3` closed-form algebra and A/A noise-floor statistics (`11.976%` `1T`, `31.435%` `8T`) independently.
