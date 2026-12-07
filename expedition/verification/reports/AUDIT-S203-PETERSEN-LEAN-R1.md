# SOP-11 / SOP-20 R1 External 2-CLI Adversarial Audit Report — Track S203 (`EXP-Q101b`: Petersen `P_10 = KG(5,2)`, Pure-`Init` Lean `4.36.0`, Aquarius/Unit-Dials CRT, Winding, & `Had.16.3 -3/7`)

- **Audit Target:** `$HOME/Projects/expedition/track-s203-petersen-lean/` (`9` files, `3,109` lines) — pre-PR audit for `Foundation-0/math0` (plus `quotient-lp-bounds` & `bayt-al-hikma`).
- **Upstream Claimed Verdict:** `STAGE1_VERDICT.json` (`987a662a7297048249172ff05defdb9ee9eb2fe2110288a7f8fc508d491d1577`): `overall_pass = true`, `5/5` `kill_gates = true`, `29/29` pure-`Init` Lean `4.36.0` theorems (`0` axioms), `11/11` `R5` controls killed, `payload_sha256 = 058b0be7168ef73b31f0ec01326b612562f94e69a0fc1d7fba28233c48bdc1a2`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU/PyTorch/Claude invocations, `0` `__pycache__`/`.lake`/symlinks retained in track dir), blind prompts (`BLIND_PROMPT_OK=1`, zero model/vendor/tier/CLI/track/SOP/home-path strings), isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s203_s205_audit/` (`PYTHONDONTWRITEBYTECODE=1`, `0444`/`0555`, `TARGET_PARITY_OK=1`, `SNAP_MANIFEST_OK=25/25`, shared SHA-256 `79cb74e8805e415f5c73e28bdce92908468c3214cc8b9493b944457750f6e53d`), deleted cleanly post-verdict (**`SNAP_DELETED=1`**).
- **Joint Adjudicated R1 Disposition:** **`NEEDS-FIX (HOLD MATH0 PR PENDING R2 REMEDIATION; CORE MATH & 29-THEOREM ZERO-AXIOM BUILD VERIFIED)`** — **`HIGH=4, MED=9, LOW=6`**
  - **Raw External Verdicts:** `muse` (`1.4.25-R9361.1`, `muse-wonder-full-1.0`): **`NEEDS-FIX | HIGH=5 | MED=10 | LOW=6`**; `vibe` (`3.1.4`, `mistral-large-4-0`): **`PASS | HIGH=0 | MED=1 | LOW=3`**.
  - **Adjudication Summary:** Live deterministic checks confirm that **the core Lean `4.36.0` build and every underlying mathematical fact in S203 are sound**: `lake build`, `lake env leanchecker --fresh PetersenAndDials`, and `lake env lean VerifyAxioms.lean` (`--check --live-lean`, `RC=0`) pass with **29/29** pure-`Init` zero-axiom theorems (`packages=[]`, matching `axiom_audit.log` verbatim), `3x -I` `--check` parity passes (`244 B`, `0db6907b...`), `--test` passes (`1/1`), `aletheia 2.1.0 audit-check` with `--allow-project-import PetersenAndDials` passes (`9/9` files, `0` leaks/asserts/safety), and independent brute-force Python checks confirm `P(P_10, 3) = 120`, `P(P_10, 4) = 12,960`, `n % 120 = 96`, `Had.16.3` `-3/7` vs Sylvester `-1/3` (with an explicit external dual `{5: 1/3, 10: 1/3, 15: -1/3}`). However, **`4` genuine `HIGH` scope/formalization/TCB gaps** require R2 remediation before opening a `Foundation-0/math0` PR: (`S203-H1`) `p10_chrom_poly_algebraic_match` does not connect `petersenCoeffs` to `P_10`'s graph (`p10Adj`/`p10Edge`) in Lean (Python Whitney bridges it); (`S203-H2`) `w9_sign_mirror_p97_counts` proves pure arithmetic (`97*96=9312`) with no orbit/group formalization; (`S203-H3`, live-reproduced) `validate_lean_axiom_lines` accepts 29 `'dummy' does not depend on any axioms` lines in default `--check`/`--test`; and (`S203-H4`) the claimed `N1` "Blanusa snark 1-cochain peeling vs blossom" verification in `verify_s203_exact.py:498-508` is only a fixed 5-cycle telescope (`5`) plus a comment. `Muse H3` (unproved Sylvester `-1/3` optimality) is downgraded to `MED` (`S203-M1`) because `-3/7 < -1/3 <= val(Sylvester)` is already proved and external verification confirmed exact dual `{5: 1/3, 10: 1/3, 15: -1/3}`.

---

## 1. CLI Provenance & Snapshot Isolation Log

| Verifier CLI | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`25` files) | Usage / Exit | Raw External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** | `muse-wonder-full-1.0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 420 muse exec --model muse-wonder-full-1.0 --prompt-file <BLIND_PROMPT_A_MUSE> --workspace <RO_SNAP_DIR> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `79cb74e8805e415f5c73e28bdce92908468c3214cc8b9493b944457750f6e53d` (`pkg_a` `9` + `pkg_b` `8` + `pkg_b_refs` `8`, `0444`) | `RC=0` (`8` model calls, `0` failed/cancelled, `0` delegation; `14` `read_file` + `4` `search` = `18` tools; `527,901` in / `447,008` cached / `15,221` out / `7,514` reasoning tok; JSONL `1,181,758 B` `8746c991...` / text `61 L`, `21,578 B` `0fe179a4...`) | **`NEEDS-FIX \| HIGH=5 \| MED=10 \| LOW=6`** *(adjudicated `4H/9M/6L`)* |
| **`vibe` (`3.1.4`)** | `mistral-large-4-0` | `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 timeout 380 $HOME/.local/bin/vibe --workdir <RO_SNAP_DIR> --model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text --prompt-file <BLIND_PROMPT_A_VIBE>` | `79cb74e8805e415f5c73e28bdce92908468c3214cc8b9493b944457750f6e53d` (`25` files, `0444`) | `RC=0` (`read_file`-only, bash/write/delegation disabled; `24 L`, `4,490 B` text `e9dc2714...`) | **`PASS \| HIGH=0 \| MED=1 \| LOW=3`** |

### Audited `Track S203` File Manifest (`TARGET_PARITY_OK=1`, `SNAP_DELETED=1`)
- `PetersenAndDials.lean` (`ad766f8737b04263a274a75dd13b6717d6f1b7ca5b4c66207fd4011418b4055b`, `71,618 B`, `1,696 L`)
- `VerifyAxioms.lean` (`6bcc215fc6c089f465e1427697154e05482d71148e6da83ece5ff590d4ef30b1`, `2,190 B`, `38 L`)
- `verify_s203_exact.py` (`3fe1ccfd3be79ca8ff7f3dcd9d3fa83273584a56a14101555ce789fd4b861f8b`, `45,871 B`, `1,034 L`)
- `STAGE1_VERDICT.json` (`987a662a7297048249172ff05defdb9ee9eb2fe2110288a7f8fc508d491d1577`, `5,112 B`, `218 L`)
- `STAGE1_REPORT.md` (`33e2f839c317d8bd0b3fc9161a8e79316fd12c1d6ec90ea9981e54a9e6784dd8`, `11,819 B`, `92 L`)
- `axiom_audit.log` (`633d81e67073173e146d8489b6164302c88dd68aa6d5cb9269fcd92420f3fe30`, `2,269 B`, `29 L`)
- `lakefile.toml` (`0de61f7988ffdebc63b2de46f26f4d08087fc89e571c750772ad3cdc16433da7`, `122 B`, `6 L`)
- `lake-manifest.json` (`024b3d2607d191e706a453fc889915b6aa9a8dee63f4b7a6fcbd966322973321`, `122 B`, `5 L`)
- `lean-toolchain` (`582a63f8f9c5128067b88778c1051cf1464c3ca9d57b9325025c051c29b774a`, `25 B`, `1 L`)

---

## 2. Adjudicated `HIGH` Findings (`4` — Hold `math0` PR Pending R2)

1. **`S203-H1` [`Muse H1`] — Lean `p10_chrom_poly_algebraic_match` never proves `petersenCoeffs` is the chromatic polynomial of `P_10`.**
   - **Location:** `PetersenAndDials.lean:574-637`; `STAGE1_REPORT.md:15`.
   - **Evidence:** `p10_chrom_poly_algebraic_match` checks only `(a)` 76 independent sets of `hasEdgeInSubset`, `(b)` hardcoded `stirlingCountsP10` / factored coefficients expanding to `petersenCoeffs` via `polyMulZ` (without evaluation soundness), and `(c)` `petersenPoly = petersenFactoredEval` over `Fin 15` (`0..14`). Nothing in Lean derives `stirlingCountsP10` or `petersenCoeffs` from `p10Adj`/`p10Edge`, so `p10_chrom_div_120` proves `120 | P(t)` for a hardcoded polynomial while only Python's Whitney rank-nullity sum bridges to `P_10`.
   - **Fix Required:** Either link `petersenCoeffs` to `p10Adj`/`p10Edge` in Lean (e.g., deletion-contraction or verified independent-set partition counting + `∀ t : Int` factored evaluation), or qualify `STAGE1_REPORT.md:15` accurately as Python-Whitney-bridged.

2. **`S203-H2` [`Muse H2` + `Vibe M1`] — `w9_sign_mirror_p97_counts` is pure arithmetic, not an orbit-decomposition theorem.**
   - **Location:** `PetersenAndDials.lean:1459-1464`; `STAGE1_REPORT.md:52`.
   - **Evidence:** The theorem states `97 * 96 = 9312 ∧ 2304 * 4 + 48 * 2 = 9312 ∧ 2304 + 48 = 2352 ∧ (97 * 97 - 1) / 4 = 2352` by `decide`, with zero representation of `(a, b) ∈ Fin 97 × Fin 97` or `(±a, ±b)` orbits (which exist only in Python at `verify_s203_exact.py:662-680`).
   - **Fix Required:** Formalize and count the `Z/2 × Z/2` sign-mirror orbits on `Fin 97 × Fin 97` via `decide` in Lean (or rename/remove from the `math0` PR theorem claim).

3. **`S203-H3` [`Muse H4` + `Vibe L3`, Live-Reproduced] — `validate_lean_axiom_lines` accepts 29 `'dummy'` lines, letting a forged `axiom_audit.log` pass default `--check`/`--test`.**
   - **Location:** `verify_s203_exact.py:781-795, 854-856, 992`.
   - **Evidence:** `validate_lean_axiom_lines` checks only line count (`29`), presence of `"does not depend on any axioms"`, and absence of forbidden tokens — never parsing theorem names or rejecting duplicates (`r5_poisoned_axiom_log_*` at `:916` literally passes `'dummy'` lines). Live call `validate_lean_axiom_lines("\n".join(["'dummy' does not depend on any axioms"] * 29), 29)` returned `{'theorems_audited': 29, 'zero_axiom_theorems': 29, ...}` (`PASS`). (`--live-lean` closes this via exact `VerifyAxioms.lean` stdout comparison.)
   - **Fix Required:** Require exact 1-to-1 ordered `'PetersenAndDials.<thm>' does not depend on any axioms` lines matching `VerifyAxioms.lean` in all modes, and label default `--check` as static-log-pinned unless `--live-lean` runs.

4. **`S203-H4` [`Muse H5`] — Claimed `N1` "Blanuša snark `1`-cochain peeling vs blossom cut" verification is unimplemented in Python.**
   - **Location:** `verify_s203_exact.py:498-508`; `STAGE1_REPORT.md:17`; `STAGE1_VERDICT.json:23`.
   - **Evidence:** Lines `500-506` evaluate `sum(1 - (h_pot[u] - h_pot[v])) == 5` along one hardcoded `P_10` 5-cycle `[0, 7, 3, 4, 9]` (an algebraic tautology for any potential on any cycle), while the blossom-cut separation claim (`|S|=5` odd cut vs 1-cochain LP) exists only in comments (`:507-508`). Yet `STAGE1_VERDICT.json:23` claims `Blanusa snark 1-cochain vs blossom verification` as an `N1` verified result.
   - **Fix Required:** Implement an explicit 1-cochain potential-peeling check and odd-set blossom-cut violation/separation test on `P_10` / Blanuša, or remove the unimplemented `1-cochain vs blossom` claim from `N1` and `STAGE1_REPORT.md`.

---

## 3. Adjudicated `MED` (`9`) & `LOW` (`6`) Findings

### `MED` Findings (`9`)
1. **`S203-M1` [`Muse H3`, Externally Verified Exact `-1/3`] — Sylvester `S0` `-1/3` exact optimality lacks a dual certificate in Lean & Python.** Both `had16_3_beats_sylvester_t6` (`PetersenAndDials.lean:1673`) and `verify_had16_3_and_pr27` (`verify_s203_exact.py:730-737`) test only uniform `w_unif = [1/6]*6`, proving `val(Sylvester) >= -1/3` (which suffices for `-3/7 < -1/3 <= val(Sylvester)`), without a dual proving `-1/3` is optimal. External LP verification here constructed an explicit Sylvester dual `y_sylv = {5: 1/3, 10: 1/3, 15: -1/3}` (`||y||_1 = 1`, column margins all `1/3`), confirming `-1/3` is mathematically exact; add it to Lean & Python.
2. **`S203-M2` [`Muse M1` + `Vibe L2`] — `p10_four_coloring_valid_and_gap` (`PetersenAndDials.lean:1109-1113`) pads with tautologies (`3*4=4*3`, `6/2=3`, `15/5=3`).** Fractional vs integer `chi'_f = 3 < 4 = chi'` LP duality is assembled in Python, not formally connected inside Lean (`6` PMs at `:744` and `<= 5` at `:905` are separate integer theorems).
3. **`S203-M3` [`Muse M2`] — `had16_3_s0_dual_simplex_lower_bound` (`PetersenAndDials.lean:1626-1671`) omits `0 <= w_i`, `sum w_i = 7`, and remaining rows `4..8, 10..14`.** Sound as an integer Farkas implication (`3*(sum w) <= 7*M`), leaving nonnegativity/rational-simplex packaging to Python.
4. **`S203-M4` [`Muse M3`] — `unit_dials_sunzi_105_and_qin_20` (`PetersenAndDials.lean:1224-1229`) omits the `105` right-inverse (`Fin 3 × Fin 5 × Fin 7`), ring-homomorphisms, and `(4,6)` 12-class non-coprime case.** All are verified in Python (`verify_s203_exact.py:565-576`).
5. **`S203-M5` [`Muse M4`] — `kenwu_pr27_roller_coaster_n17_witness` (`PetersenAndDials.lean:1688-1693`) omits oddness of the remaining mirror sums and `t(pi) = 798,783`.** Both are checked in Python (`verify_s203_exact.py:740-767`), though the alternating-run counter definition should cite its source rule inline.
6. **`S203-M6` [`Muse M5`] — `--check` (`verify_s203_exact.py:937-1020`) ignores `STAGE1_REPORT.md` & self-hash, and `4/5` `kill_gates` + `overall_pass` are literal `True`.** Live inspection confirmed zero references to `STAGE1_REPORT.md` in `verify_s203_exact.py`.
7. **`S203-M7` [`Muse M6` + `Vibe L1`, Live-Reproduced] — AST purity gate (`verify_s203_exact.py:867-883`) is bypassable.** Checks only float `Constant`s, direct `float(...)` calls, `ast.Div`, and `ast.Assert`; live reproduction confirmed `2 ** -1`, `operator.truediv(1, 2)`, and `getattr(__builtins__, 'flo'+'at')('1.5')` all pass with `{float_nodes: 0, div_nodes: 0, assert_nodes: 0}` (as do `ast.FloorDiv`/`Mod`, `Fraction("0.1")`, `complex`).
8. **`S203-M8` [`Muse M7`, Live-Reproduced] — Tautological/misrouted R5 controls (`verify_s203_exact.py:886-924`).** Live reproduction confirmed `r5_overweight_dual_matching` (`:890`) raises `PRIMAL_UNCOVERED_EDGE: Edge 1 covered by 0 < 1` before testing dual infeasibility; `r5_deg3_zero_charge_claim` & `r5_bad_had16_dual_l1` don't call domain verifiers; and `r5_poisoned_axiom_log_*` trigger on missing `"does not depend"` even without the forbidden-axiom check.
9. **`S203-M9` [`Muse M8, M9, M10`, Live-Reproduced] — Bool/int looseness, incomplete static Lean keyword scan, and missing Lean-vs-Python cross-binding.** `loaded == payload` (`:1019`) equates `True == 1`, and `verify_edge_coloring_valid` (`:262`) / `verify_prime_factorization` (`:224`) accept `bool` via `isinstance(..., int)` (both live-reproduced); static Lean scan (`:820-824`) lacks `\baxiom\b`, `unsafe`, `extern`, `Lean.ofReduceNat` and doesn't strip strings (closed by `--live-lean`); and Lean constants (`p10Edge`, `petersenCoeffs`, `had16_3RowList`) are matched to Python only by human inspection/hashes.

### `LOW` Findings (`6`)
1. **`S203-L1` [`Muse L1`]:** `target_n_excluded_from_Z_and_Q: True` (`verify_s203_exact.py:520`) is literal without asserting monicity `p_whitney[-1] == 1` for RRT.
2. **`S203-L2` [`Muse L2`]:** `aquarius_coboundary_telescope` (`PetersenAndDials.lean:1199`) is a generic telescoping identity and `aquarius_junction_nand_nor` (`:1169`) uses integer thresholds (`1/6` margin is Python-only).
3. **`S203-L3` [`Muse L3`]:** `build_blanusa_first_snark` / `check_graph_girth5` (`verify_s203_exact.py:164, 376`) don't explicitly assert adjacency symmetry, looplessness, or `[3]` cubic regularity (verified `[3]` & `27` edges live).
4. **`S203-L4` [`Muse L4`]:** Missing `from collections.abc import Sequence` for annotation at `verify_s203_exact.py:254` (deferred at runtime by `from __future__ import annotations`).
5. **`S203-L5` [`Muse L5` + Docstring]:** `count_proper_3_edge_colorings` (`verify_s203_exact.py:268`) counts S3-canonical colorings (`0` exact; nonzero would undercount 6x); docstring `:17` mentions `SiliQuant matrix match` though `HAD_16_3_STRINGS` is standalone.
6. **`S203-L6` [`Muse L6` + `Vibe L3`]:** Guarded catch-all defaults in total Lean helpers (`p10Pair`, `p10Edge`, `had16_3`, `listGetNat`), and `--live-lean` (`verify_s203_exact.py:852`) silently passes if `axiom_audit.log` is absent.

---

## 4. Deterministic CPU-Only & Independent Verification Ledger

1. **Live Lean `4.36.0` Kernel & Axiom Audit (`verify_s203_exact.py --check --live-lean`):**
   - **`PASS`** — `RC=0` in isolated temp copy (`.lake` / `.pyc` clean): `lake build`, `lake env leanchecker --fresh PetersenAndDials`, and `lake env lean VerifyAxioms.lean` all succeeded; **29/29** public theorems printed `does not depend on any axioms` (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), matching `axiom_audit.log` byte-for-byte.
2. **`3x -I` Parity & `--test` (`verify_s203_exact.py --check` under `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`PASS`** — `RC=0`, bit-identical stdout (`244 B`, `sha256 = 0db6907b1306d599db1adb7d9ba79021a2d729dd6983b166f565a63add44fb1b`): `overall_pass=true`, `lean_theorems_zero_axioms=29`, `p10_integrality_gap_q="4/3"`, `had16_3_s0_val_d_q="-3/7"`, `r5_controls_killed=11`, `payload_sha256=058b0be7168ef73b31f0ec01326b612562f94e69a0fc1d7fba28233c48bdc1a2`; `--test` `Ran 1 test in 0.293s, OK`.
3. **`aletheia 2.1.0 audit-check` (`--lean-audit --allow-project-import PetersenAndDials --scripts verify_s203_exact.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
   - **`PASS`** — `RC=0`, `9/9` files scanned, `1/1` R4 script `PASS`, `2/2` Lean files clean (note: without `--allow-project-import PetersenAndDials`, `VerifyAxioms.lean:1` flags `LEAN4_NON_INIT_IMPORT PetersenAndDials`), `0` CRLF, `0` `__pycache__`, `0` bare asserts, `0` path/host leaks, `0` safety findings, `0` ancestor permission findings, `0` symlinks.
4. **Independent Pure-Python Verification & Live Defect Reproduction:**
   - Brute-force vertex coloring enumeration over all `3^10 = 59,049` and `4^10 = 1,048,576` assignments directly gave `P(P_10, 3) = 120` and `P(P_10, 4) = 12,960`; `P10_WITNESS_4` had `0` conflicts using colors `[0,1,2,3]`; Blanuša had `18` vertices, `27` edges, degrees `[3]`; `targetN % 120 == 96` and prime factorization verified; `Had.16.3` orthogonality + primal `3/7` + Sylvester uniform `1/3` + new explicit Sylvester dual `{5: 1/3, 10: 1/3, 15: -1/3}` (`||y||_1 = 1`, margins all `1/3`) verified.
   - Live-reproduced `S203-H3` (`29x 'dummy'` log accepted), `S203-M7` (`2**-1`, `operator.truediv`, `getattr`), `S203-M8` (`r5_overweight_dual_matching` dying on `PRIMAL_UNCOVERED_EDGE`), and `S203-M9` (`bool` accepted by `verify_edge_coloring_valid` & `verify_prime_factorization`). Snapshot deleted cleanly (`SNAP_DELETED=1`, `TARGET_PARITY_OK=1`).
