# Blinded European Independent Read-Only Audit: `VIBE-E46` (`Foundation-0/ground0#50`)

- **Audit ID:** `VIBE-E46` (`VIBE-E46-GROUND0-PR50-DEC14`)
- **Date (UTC):** `2026-12-14 14:38Z`
- **Target PR:** [`Foundation-0/ground0#50`](https://github.com/Foundation-0/ground0/pull/50) (`feat/popper-to-lean-and-kissing-d17-23`)
  - **PR Head Commit:** `327d53486b019fb62b7007e35f3099a2b2985389`
  - **Base Branch (`main`):** `9e9023ab4578ee2a382de1a20604c117aed6de78`
  - **Diff Footprint:** `16` added files (`15` under `studies/popper-to-lean-and-kissing-d17-23/` + `.github/workflows/popper-to-lean-and-kissing-d17-23.yml`) + `1` modified file (additive root `SHA256SUMS`, `+16/-0` lines) = **`17` PR files** (`+7,828 / -0` lines, `326,809 B` across the `16` added files); staged with blinded `PR_SUMMARY.md` (`3,943 B`) and `SHA256SUMS_DIFF.patch` -> **`18` blinded review target files** (`7,899` total staged lines)
  - **Live GitHub CI Status:** **`8 / 8` non-skipped checks GREEN** + `1` `SKIPPED` (`pages / deploy`; `OPEN`, `isDraft=False`, `mergeable=MERGEABLE`):
    - `popper-to-lean-and-kissing-d17-23 / Pure-Init Lean 4.36.0 & 3-Mode Python Replay` — `SUCCESS` (`runs/49307033831/job/151714147411`): Lean `v4.36.0` SHA-256-verified tarball, `lake build` `rc=0`, `leanchecker --fresh` `rc=0` on `KissingD17To23`, `PopperSurvivors`, and `VerifyAxioms`, `81` theorems audited (`8` `[]`, `73` `[propext]` only), `21/21` mutations killed, `SHA256SUMS: OK`, `0` `.lake`/`__pycache__`
    - `verify / verify` — `SUCCESS` (`runs/49307033759/job/151714147466`)
    - `pages / build` — `SUCCESS` (`runs/49307033803/job/151714148613`); `pages / deploy` — `SKIPPED` (`runs/49307033803/job/151714245869`)
    - `CodeQL / Analyze (actions)` (`job/151714137868`), `Analyze (c-cpp)` (`job/151714137301`), `Analyze (javascript-typescript)` (`job/151714137948`), `Analyze (python)` (`job/151714137753`), `CodeQL` (`runs/151714514289`) — all `SUCCESS`
- **Blinded Reviewer:** `vibe 3.2.1` / `mistral-large-4-0` (`--read-only --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) launched via plugin `scripts/ext_worker_run.py`
  - **Blinding Integrity:** `0` model/vendor/tier/CLI/organization names, `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`), `0` personal filesystem paths in both blinded prompt (`7,885 B`, `sha256:1f7b657499c72bc2a9711911e2b048537e024008b781afdc037d2ea25abace4f`, `PROMPT_BLINDING_HITS=[]`) and staged `PR_SUMMARY.md` (`3,943 B`, `sha256:9ff836509d5464a80a8b646e7c50e031468d9975a87926d02afe483131671d17`, `PR_SUMMARY_BLINDING_HITS=[]`)
  - **Tool Telemetry:** `cli=vibe rc=0`, elapsed `70.6 s`, **`33 / 33` completed `file_system.read_file` calls** (`0` failures, `0` denials, `0` bash/write calls), **`18 / 18` (`100.0%`) unique staged files read `100.0%` end-to-end (`7,899 / 7,899` lines)**
  - **Raw Log:** `scratch/VIBE_E46_GROUND0_PR50.log` (`445,854 B`, `sha256:c32583771d0d3165f84114eefe8d4a8a3245045b5a42f4f21d11ed645877d28c`)
- **Resource & Isolation Envelope (`SOP-11` / `K-06` / `H4`):**
  - `$0` cloud spend, `0` Claude (`H4`), `0` local GPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`), `0` local `lake build` (`MemAvailable` `~1,051 MiB < 1,500 MiB` threshold; Lean `4.36.0` kernel purity verified via live GH Actions `leanchecker --fresh` receipt + independent static Lean AST/axiom audit), `0` `__pycache__` / `*.pyc` artifacts
  - Peak child RSS across all local offline replays (`verify_all.py`: `24.36–24.64 MiB`; `test_mutations.py`: `23.89–24.14 MiB`; `scripts/verify_ground0.py`: `22.20–22.37 MiB`; zero-shared-code checks: `10.43–12.35 MiB`) — all strictly `< 25 MiB` (well under `< 128 MiB` host cap)
  - Isolated snapshot (`$HOME/.cache/aletheia-snaps/ground0_pr50_audit/`) verified **`17 / 17` Git blob SHAs matched**, `sha256sum -c` **`OK`** on both root and study `SHA256SUMS`, locked `chmod -R a-w` during blinded review, restored to pristine git tree for offline replay, and **completely purged post-verdict** (`SNAPSHOT_REMOVED_OK`)

---

## 1. Verdict & Severity Summary

| Track | Verdict | BLOCKER (`B`) | MAJOR (`M`) | MINOR (`m`) | NIT (`N`) | Notes / Merge Readiness |
|---|---|:---:|:---:|:---:|:---:|---|
| **Blinded Reviewer (`vibe` / `mistral-large-4-0`, raw)** | **`PASS_WITH_MINOR`** | `0` | `0` | `1` | `0` | Caught `README.md:14–15` degree `14 -> 13` mismatch for `d = 20, 21` (`m1` confirmed valid) |
| **Blinded Reviewer (adjudicated valid)** | **`PASS_WITH_MINOR`** | `0` | `0` | `1` | `0` | Sole blinded finding confirmed valid (`m1`); minor citation-offset & bookkeeping slips in reviewer prose noted in §2.2 |
| **Combined Adjudicated (`VIBE-E46` = Blinded + Independent Source / 0-Shared-Code / Replay)** | **`PASS_WITH_MINOR`** | **`0`** | **`0`** | **`3`** | **`1`** | **MERGE-READY** (`0` blockers/majors; `8/8` CI GREEN; all `81` Pure-`Init` Lean theorems, `d = 17..23` Delsarte certs, `23` Popper refutations, `21/21` mutations & repo verifier confirmed; `3` non-blocking `README.md` prose/scope accuracy fixes) |

All three verification pillars of `Foundation-0/ground0#50` pass blinded review, full-source inspection, zero-shared-code independent re-derivation, 3-mode Python isolated parity, `21/21` mutation kills, repo-wide `scripts/verify_ground0.py`, `aletheia audit-check`, and `8/8` live GitHub Actions CI checks (including `leanchecker --fresh` on Lean `v4.36.0`) with **`0` Blockers and `0` Majors**:

1. **Pure-`Init` Lean `4.36.0` Kernel Purity & Non-Vacuity (`81 / 81` Public Theorems):**
   - Exact 1-to-1 bijection between `lean/VerifyAxioms.lean` (`81` `#print axioms` declarations), `lean/axioms_manifest.txt` (`81` lines), and public `theorem` declarations across `lean/KissingD17To23.lean` (`25` public + `24` private) and `lean/PopperSurvivors.lean` (`56` public + `88` private = `46` universal + `10` refutation/witness).
   - Zero forbidden tokens across the entire Lean tree: `0` `Mathlib`, `0` `sorry`/`admit`, `0` `axiom`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `native_decide`/`ofReduceBool`, `0` `trustCompiler`/`implemented_by`/`extern`/`unsafe`/`partial`.
   - Live GH Actions `leanchecker --fresh` (`runs/49307033831/job/151714147411`) exited `rc = 0` on all `3` modules with `8` axiom-free (`[]`) and `73` `[propext]`-only theorems matching `lean/axioms_manifest.txt` verbatim.
2. **Part A — Exact Delsarte–Gegenbauer Kissing Bounds (`d = 17..23`):**
   - Independently verified 100% field-for-field identity across all `11` fields (`d`, `deg`, `ub`, `dLhs`, `dLhsRed`, `dRhsRed`, `cNum`, `cScaled`, `rlin`, `llin`, `quads`) + `R = [0]` + exact `f_d(1)` between `lean/KissingD17To23.lean` and `certificates/kissing_d17_23_certs.json` for all `7` dimensions (`d = 17..23`: `12218`, `17877`, `25900`, `37974`, `56851`, `86537`, `128095`).
   - Exact `d = 23` certificate evaluates to `f_23(1) = 128095.9475552547... < 128096`, rigorously proving `M ≤ 128095` inside Lean's kernel (`delsarte_kissing_bound_d23`, conditional on explicit Schoenberg PSD hypothesis `hpsd` honestly disclosed at `README.md:56`).
3. **Part B — Popper Escalation (`46` Universal Theorems + `23` Empirical-Survivor Refutations):**
   - All `46` universal theorems across Families A–D (`7` `sym2`, `11` `sym3`, `2` `mmat3` including the exact 8-term nonnegative $3\times 3$ M-matrix Ostrowski decomposition, `6` `kuramoto` 3-cycle Kron, `8` Family B including general-$n$ Q4 quantization master theorems `q4_general_n_master` & `q4_zero_dc_sharp_master`, `4` `nat_ge_2`, `2` `sidon`, `6` `F_2`/CSS) are genuinely quantified and mathematically sound.
   - All `13` refutation clusters (`23` distinct refuted Popper IDs: `11` inside-box + `12` late-scale) were independently re-verified with zero shared code — including exhaustive `(px)^2` divisor non-existence for Erdős–Straus `p = 526681` on `x ∈ [131671..131681]` with minimal `x = 131682` (`4x - p = 47`), `[[31, 21, 3]]` Quantum Hamming CSS, and exact brute-force `2^13 = 8,192` kernel-vector distance verification for `[[25, 1, 5]]` rotated surface code (`orth_ok = True`, `r_X = r_Z = 12`, `k = 1`, `w_max = 4`, `d_X = d_Z = 5`).

---

## 2. Adjudicated Findings Table (Deduplicated, Line-Verified)

### 2.1 Confirmed Findings (`0B / 0M / 3m / 1N`)

| ID | Severity | Source | Location | Verified Evidence | Recommended Action |
|---|---|---|---|---|---|
| **m1** | **MINOR** | **Both** (Blinded `MINOR-1` + Independent) | `studies/popper-to-lean-and-kissing-d17-23/README.md:14–15` vs `lean/KissingD17To23.lean:892–894, 922–924` & `certificates/kissing_d17_23_certs.json` | The Part A table at `README.md:14–15` lists Degree **`14`** for `d = 20` and `d = 21`, whereas BOTH `lean/KissingD17To23.lean` (`cert_d20` L892/894, `cert_d21` L922/924) and `certificates/kissing_d17_23_certs.json` use **`deg = 13`** (only `d = 22, 23` use degree `14`). Pure prose-table error; zero mathematical or certificate impact. | Change Degree from `14` to `13` on lines 14 and 15 of `README.md`. |
| **m2** | **MINOR** | Independent 0-shared-code audit *(missed by blinded reviewer)* | `studies/popper-to-lean-and-kissing-d17-23/README.md:19` vs `certificates/kissing_d17_23_certs.json` (`d=23` `"f1"`) & `lean/KissingD17To23.lean:982–1002` (`cert_d23`) | `README.md:19` states `f_23(1) = 128095.887...`, whereas exact rational evaluation of BOTH `certificates/kissing_d17_23_certs.json` (`d = 23` `"f1"`) AND `cert_d23` (`sum(cScaled) / dLhs`) gives `10218600579671656674655850953249631918199783941311425708183921852522618750 / 79773019948689783662449551448785147972018182653862424181074174963059` = **`128095.9475552547...`** (`~0.06` higher, likely a pre-rationalization LP decimal; matches `ground0#49` exact `d = 23` value). Since `128095.947555... < 128096`, the kernel-proved upper bound `M ≤ 128095` is 100% unaffected. | Update `128095.887...` to `128095.9475...` (or `128095.947555...`) at `README.md:19`. |
| **m3** | **MINOR** | Independent full-source audit *(Law-4 scope honesty)* | `studies/popper-to-lean-and-kissing-d17-23/README.md:32, 54–58` vs `lean/PopperSurvivors.lean:2959–3003` | `README.md:32` (under `46 Universal Theorems in PopperSurvivors.lean`) states that achieving `d_X + d_Z = n + 1` with `r_X, r_Z, k ≥ 1` over `F_2` forces every pair `e_i + e_j` orthogonal to both check spaces, collapsing them to `⟨11…1⟩` at `n = 3`, so `d_X + d_Z ≤ n` and `4 d_X d_Z ≤ n^2` hold universally. While `d_X + d_Z ≤ n` IS mathematically true (independently verified both analytically and exhaustively over `28,422` binary CSS codes across `n = 3..6`, `0` violations), Lean does **not** prove `(H_X H_Z^T = 0 ∧ r_X, r_Z, k ≥ 1) → d_X + d_Z ≤ n` end-to-end: `css_singleton_and_degen_corollaries` (`L2959–2965`) takes `hstrict : dx + dz ≤ n` as an explicit hypothesis (as `f2_singleton_repaired_n_ge_2` takes `hsing : k + d ≤ n + 1`), `css_all_pairs_orth_implies_const_bits` (`L2989–2995`) proves the 3-line bit-constancy lemma, and `css_strict_singleton_k1_obstruction` (`L2997–3003`) assumes `rx = 1, rz = 1, k = 1, k + rx + rz = n` to derive `n = 3 ∧ popcountN 3 7 % 2 = 1`. In addition, the prose sketch omits the rank-reduction step ruling out `r_X ≥ 2` or `r_Z ≥ 2`, and `Scope and Limitations` (`README.md:54–58`) discloses `hpsd` and the Python exhaustive checks but omits the Lean CSS Singleton hypothesis boundary. | Add a brief bullet in `README.md` `Scope and Limitations` clarifying that `f2_singleton_repaired_n_ge_2` and `css_singleton_and_degen_corollaries` take the Singleton inequalities (`k + d ≤ n + 1`, `k + d_X + d_Z ≤ n + 2`, `d_X + d_Z ≤ n`) as explicit hypotheses while `css_all_pairs_orth_implies_const_bits` and `css_strict_singleton_k1_obstruction` formalize the rank-`1` all-ones / `n = 3` parity contradiction kernels; tighten `README.md:32` prose accordingly. |
| **N1** | **NIT** | Independent full-source audit *(defense-in-depth)* | `studies/popper-to-lean-and-kissing-d17-23/python/verify_all.py:198–219`; `lean/PopperSurvivors.lean:3078–3114` | (a) `verify_all.py:198–219` regex-verifies `d`, `deg`, `ub`, `cNum`, and `cScaled[k]/dLhs == c_k` between `KissingD17To23.lean` and `kissing_d17_23_certs.json`, without cross-checking `dLhsRed`, `dRhsRed`, `rlin`, `llin`, or `quads` against the JSON (soundness is still fully guaranteed by Lean's `delsarte_cert_valid_d*` kernel check, and our independent audit verified 100% parity across all `11` fields for all `7` dimensions); (b) the multiplicative prime-power refutation theorems in `PopperSurvivors.lean:3078–3114` take explicit prime-factor lists (`2..29`, `109`) whose primality/distinctness is verified by `is_prime_exact`/`factorize_exact` in `verify_all.py` rather than inside Lean (trivially prime and already cross-checked). | Optional polish: extend `verify_all.py:198–219` to compare `rlin`, `llin`, `quads`, `dLhsRed`, `dRhsRed` against `KissingD17To23.lean`. |

### 2.2 Blinded Reviewer Calibration Notes (`0` False Positives; Minor Citation Offsets)

- **Blinded `MINOR-1` (`m1`) — CONFIRMED VALID:** The blinded reviewer independently identified the exact `d = 20, 21` degree `14` vs `13` discrepancy between `README.md` and the Lean/JSON certificates with `0` false positives.
- **Minor reviewer bookkeeping inaccuracies corrected in adjudication (non-impacting):**
  1. Line citations in the blinded summary gave `README.md:18–19` and `KissingD17To23.lean:~920/~960`; exact verified lines are `README.md:14–15` and `KissingD17To23.lean:892–894` (`cert_d20`), `922–924` (`cert_d21`).
  2. Reviewer prose mentioned `13 non-self files` for study `SHA256SUMS`; the manifest actually lists **`14`** non-self files (`15` total files in the study directory minus `SHA256SUMS` itself).
  3. Reviewer prose parenthetically itemized the `46` universal theorems with `4 F2/CSS` (summing to `44`), whereas `PopperSurvivors.lean` actually contains **`6` `F2`/CSS** universal theorems (`f2_plotkin_sum_wt_identity`, `f2_plotkin_bound_sym_1303`, `f2_singleton_repaired_n_ge_2`, `css_singleton_and_degen_corollaries`, `css_all_pairs_orth_implies_const_bits`, `css_strict_singleton_k1_obstruction`), making the exact total `7 + 11 + 2 + 6 + 8 + 4 + 2 + 6 = 46` universal + `10` refutation/witness = **`56`** public theorems (`+ 25` in `KissingD17To23.lean` = **`81`** total).

---

## 3. Cryptographic File Manifest & Blinded Read Coverage (`17` PR Files + `2` Staging Helpers)

Verified **`17 / 17` Git blob SHAs matched** against PR head `327d53486b019fb62b7007e35f3099a2b2985389`, `sha256sum -c` **`OK`** on root `SHA256SUMS` (`+16/-0`) and local study `SHA256SUMS` (`14/14` non-self entries), and **`18 / 18` (`100.0%`) staged files read `100.0%` end-to-end** (`33 / 33` completed `file_system.read_file` calls, `0` failures/denials):

| File Path | Status | Lines | Bytes | Git Blob (12) | SHA-256 (16) | Blinded `read_file` Calls & Coverage |
|---|---|--:|--:|---|---|---|
| `.github/workflows/popper-to-lean-and-kissing-d17-23.yml` | Added | 70 | 2,666 | `0a3446cf25a0` | `00e108cdc0c9393f` | `1` call: `L1–70` (`100%`) |
| `SHA256SUMS` *(diff staged as `SHA256SUMS_DIFF.patch`)* | Modified | 581 *(+16/-0)* | 71,096 | `a11961ab449f` | `711ac3495a952b10` | `1` call: full diff (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/LICENSE` | Added | 202 | 11,358 | `d64596567334` | `cfc7749b96f63bd3` | `1` call: `L1–202` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/README.md` | Added | 65 | 10,598 | `1eace70e7cab` | `9411dc7d67d1e6c6` | `1` call: `L1–65` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/SHA256SUMS` | Added | 14 | 1,243 | `73c66c7d99a8` | `8e5bbff4d57fd619` | `1` call: `L1–14` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/certificates/kissing_d17_23_certs.json` | Added | 1,042 | 24,141 | `20b2cfc64677` | `3285560d7342d4ac` | `3` calls: `L1–360, 361–720, 721–1042` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/certificates/popper_escalation_witnesses.json` | Added | 833 | 21,155 | `ead113d3c2c1` | `7c2c94b9436ad1a3` | `3` calls: `L1–300, 301–600, 601–833` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/check.sh` | Added | 33 | 1,295 | `cf6a93941874` | `629633085f22d46c` | `1` call: `L1–33` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/lean/KissingD17To23.lean` | Added | 1,019 | 51,690 | `825ceadb48fa` | `eecf5977416bb544` | `3` calls: `L1–400, 401–730, 731–1019` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/lean/PopperSurvivors.lean` | Added | 3,183 | 151,489 | `79726e827236` | `2446d32afa2e8990` | `8` calls: `L1–420..2861–3183` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/lean/VerifyAxioms.lean` | Added | 96 | 6,799 | `6a9d990af1a0` | `fd43d21ddc4b0e35` | `1` call: `L1–96` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/lean/axioms_manifest.txt` | Added | 81 | 7,588 | `1c074c48493f` | `240feb842cc9ab09` | `1` call: `L1–81` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/lean/lake-manifest.json` | Added | 4 | 93 | `bdb81eb7dac4` | `bba5bf67ce7cd51f` | `1` call: `L1–4` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/lean/lakefile.toml` | Added | 13 | 283 | `f86cfd071eb9` | `cdc3d75052d1f63e` | `1` call: `L1–13` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/lean/lean-toolchain` | Added | 1 | 25 | `00f848359b1c` | `582a63f8f9c51280` | `1` call: `L1` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/python/verify_all.py` | Added | 874 | 34,913 | `c22a30a31b80` | `74455fb1eb12d495` | `3` calls: `L1–320, 321–620, 621–874` (`100%`) |
| `studies/popper-to-lean-and-kissing-d17-23/tests/test_mutations.py` | Added | 282 | 10,098 | `d6492ad24c2d` | `b8f3a1d0af0c63a1` | `1` call: `L1–282` (`100%`) |
| `PR_SUMMARY.md` *(blinded staging summary)* | Helper | — | 3,943 | — | `9ff836509d5464a8` | `1` call: full (`100%`) |

---

## 4. Independent Offline Replay, Zero-Shared-Code & Hygiene Verification

Executed against the pristine checkout (`git status --short` empty, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):

1. **Explicit 3-Mode Isolated Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `studies/popper-to-lean-and-kissing-d17-23/python/verify_all.py`: `rcs=[0, 0, 0]`, `stderr=[0, 0, 0]`, stdout `671 B` (`sha256:f1fd39dcb01ad756`), **`BYTE_PARITY=True`**, `verdict=PASS`, peak RSS `24.36–24.64 MiB`.
   - `studies/popper-to-lean-and-kissing-d17-23/tests/test_mutations.py`: `rcs=[0, 0, 0]`, `stderr=[0, 0, 0]`, stdout `3,208 B` (`sha256:03310b929d698f9c`), **`BYTE_PARITY=True`**, **`21/21` mutations killed**, `verdict=PASS`, peak RSS `23.89–24.14 MiB`.
   - Repo-wide `scripts/verify_ground0.py`: `rcs=[0, 0, 0]`, `stderr=[0, 0, 0]`, stdout `108 B` (`sha256:529af638df1f598f`), **`BYTE_PARITY=True`**, `topics: 11 | theorems_indexed: 6043 | findings: 0 | VERDICT: PASS`, peak RSS `22.20–22.37 MiB`.
   - `__pycache__` / `*.pyc` count after all runs: **`0`**.
2. **Zero-Shared-Code Mathematical Re-Verification (`Fraction` / `int`, `10.43–12.35 MiB` RSS):**
   - **Delsarte–Gegenbauer Certificates (`d = 17..23`):** All `11` certificate fields + `R = [0]` + exact `f_d(1)` match 100% between `KissingD17To23.lean` and `kissing_d17_23_certs.json`:
     - `d=17` (deg `13`): `12218.8061317646...` (`ub=12218`)
     - `d=18` (deg `13`): `17877.6720959218...` (`ub=17877`)
     - `d=19` (deg `13`): `25900.7842891186...` (`ub=25900`)
     - `d=20` (deg `13`): `37974.4869137265...` (`ub=37974`)
     - `d=21` (deg `13`): `56851.9620832618...` (`ub=56851`)
     - `d=22` (deg `14`): `86537.5709134974...` (`ub=86537`)
     - `d=23` (deg `14`): **`128095.9475552547...`** (`ub=128095 < 128096`)
   - **All `13` Popper Refutation Clusters (`23` Unique IDs = `11` inside-box + `12` late-scale):** Independently re-verified `[W1]`–`[W13]`:
     - `[W1]` FWHT spike (`q4_rel_mse(y) = 1/15 > 1/16 > 1/25`, `196·q4_rel_mse(y)/crest_y^2 = 7/8 > 3/4`); `[W2]` FWHT ternary self-dual (`16/9 < 2`, `8/3 < 3`);
     - `[W3]` `23# = 223092870` (`6 φ = 218972160 < n`); `[W4]` `720720` (`5 σ = 16248960 > 15135120 = 21n`); `[W5]` `4658179125600` (`σ = 27214258176000 > 5n`);
     - `[W6]` Erdős–Straus prime `p = 526681 ≡ 1 (mod 840)` (exhaustive divisor check of `(px)^2` confirms `0` solutions on `x ∈ [131671..131681]`; minimal `x = 131682`, `4x - p = 47 > 40 > 31`);
     - `[W7]` `(1, 1259, 1260)` (`τ = 36 > 32`); `[W8]` `(1, 55439, 55440)` (`σ = 232128 > 221764`); `[W9]` Reyssat ABC (`2 + 3^10·109 = 23^5 = 6436343 > 752100`);
     - `[W10]` Sidon `[3, 4]` (`7 > 4`); `[W11]` `[1, 1, 1]` binary linear (`2 > 1`, `20 > 15`); `[W12]` `[[31, 21, 3]]` Quantum Hamming CSS (`189 > 186`, `126 > 93`);
     - `[W13]` `[[25, 1, 5]]` rotated surface code (`orth_ok = True`, `r_X = r_Z = 12`, `k = 1`, `w_max = (4, 4)`, exact brute-force over all `2^13 = 8,192` kernel vectors gives `d_X = d_Z = 5 > 4`).
   - **Exhaustive Binary CSS Strict Singleton Check (`d_X + d_Z ≤ n`):** Independently verified `0` violations across all valid orthogonal binary CSS pairs (`r_X, r_Z, k ≥ 1`): `n = 3` (`21` pairs, `max = 3`), `n = 4` (`315` pairs, `max = 4`), `n = 5` (`4,650` pairs, `max = 5`), `n = 6, k = 1` (`23,436` pairs, `max = 6`).
3. **CI Workflow Hardening, AST & Public Hygiene Gates:**
   - `.github/workflows/popper-to-lean-and-kissing-d17-23.yml`: exemplary CI hygiene — commit-SHA-pinned `actions/checkout` (`persist-credentials: false`), `actions/setup-python`, `actions/cache`, `permissions: contents: read`, `timeout-minutes: 25`, SHA-256-verified Lean `v4.36.0` release tarball (`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`), and clean-tree post-check (`0` `.lake`/`__pycache__`).
   - Python AST scan (`verify_all.py`, `test_mutations.py`): `0` float literals, `0` `float()` calls, `0` bare `assert`s; all `Div` nodes are `pathlib.Path / ...` or exact `Fraction / Fraction`.
   - JSON duplicate-key check across all `3` JSON files: `0` duplicate keys.
   - Public-repo hygiene regex sweep across all `16` PR files: `0` home paths, `0` secrets, `0` internal IDs, `0` AI/vendor names, `0` symlinks, `0` CRLF.
   - `aletheia audit-check --lean-audit --allow-project-import KissingD17To23 --allow-project-import PopperSurvivors --safety-scan --include-host-hygiene` on `studies/popper-to-lean-and-kissing-d17-23/` (`15` files) and `.github/workflows/popper-to-lean-and-kissing-d17-23.yml` (`1` file): both **`PASS`** (`RC=0`, `0` findings/leaks/notices/bare_asserts/CRLF/pycache).

---

## 5. Snapshot Cleanup Receipt

Post-verdict, `$HOME/.cache/aletheia-snaps/ground0_pr50_audit/` was unlocked (`chmod -R u+w`), recursively deleted (`rm -rf`), its parent directory `$HOME/.cache/aletheia-snaps/` removed if empty (`SNAPSHOT_REMOVED_OK`), and temporary `/var/tmp/` audit scratch files purged.
