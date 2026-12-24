# Blinded European Independent Read-Only Audit: `VIBE-E43` (`Foundation-0/ground0#49`)

- **Audit ID:** `VIBE-E43` (`VIBE-E43-GROUND0-PR49-DEC14`)
- **Date (UTC):** `2026-12-14 12:40Z`
- **Target PR:** [`Foundation-0/ground0#49`](https://github.com/Foundation-0/ground0/pull/49) (`feat/frontier-math-certificates-w2`)
  - **PR Head Commit:** `9ae96135a7a83f8aaf405eda965f3d9482b8ce77`
  - **Base Branch (`main`):** `9e9023ab4578ee2a382de1a20604c117aed6de78`
  - **Diff Footprint:** `11` added files (`studies/frontier-math-certificates-w2/` + `.github/workflows/frontier-math-w2.yml`) + `1` modified file (`SHA256SUMS`, `+11/-0` lines) = **`12` PR files** (`24,718` lines, `511,486 B`); staged with `PR_SUMMARY.md` (`28 L`, `3,967 B`) and `SHA256SUMS_DIFF.patch` (`26 L`) -> **`13` blinded review target files**
  - **Live GitHub CI Status:** **`8 / 8` non-skipped checks GREEN** + `1` `SKIPPED` (`pages / deploy`; `mergeable=MERGEABLE`, `isDraft=False`):
    - `frontier-math-w2 / verify-frontier-math-w2` — `SUCCESS` (`runs/49285784895/job/151639953480`)
    - `verify / verify` — `SUCCESS` (`runs/49285784600/job/151639951477`)
    - `pages / build` — `SUCCESS` (`runs/49285784674/job/151639951996`); `pages / deploy` — `SKIPPED` (`job/151640017918`)
    - `CodeQL / Analyze (actions)` (`job/151639944264`), `Analyze (c-cpp)` (`job/151639943729`), `Analyze (javascript-typescript)` (`job/151639944552`), `Analyze (python)` (`job/151639944197`), `CodeQL` (`runs/151640178745`) — all `SUCCESS`
- **Blinded Reviewer:** `vibe 3.2.1` / `mistral-large-4-0` (`--read-only --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) launched via plugin `scripts/ext_worker_run.py`
  - **Blinding Integrity:** `0` model/vendor/tier/CLI names, `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`), `0` personal filesystem paths in blinded prompt (`8,281 B`, `sha256:1bc839f875df24eff68ab2c90c5bebefc27a86a50948a3aeaeaa8d2bbdacbff7`, regex-verified `BLINDING_HITS=0`)
  - **Tool Telemetry:** `cli=vibe rc=0`, elapsed `151.8 s`, **`38 / 38` completed `file_system.read_file` calls** (`0` read failures) + `2` denied `file_system.bash` calls (confirming strict read-only tool enforcement), **`13 / 13` (`100%`) unique staged files read** (100% end-to-end across all `11` code/doc/workflow/receipt/summary files + targeted coverage across both multi-thousand-line JSON atlases)
  - **Raw Log:** `vibe_e43_raw.json` (`323,762 B`, `sha256:0e00ee2b209a1a1711ffb155a42df465530ae60cc8c0c36d1ac9892dade980fb`)
- **Resource & Isolation Envelope (`SOP-11` / `K-06` / `H4`):**
  - `$0` cloud spend, `0` Claude (`H4`), `0` local GPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`), `0` local `lake build`, `0` `__pycache__` / `*.pyc` artifacts
  - Peak child RSS during full `check.sh` replay (including GCC `-O2` + `-fsanitize=address,undefined`, live `10^7`/`10^6` sieves, 3-mode Python parity, and 18/18 mutations): **`117.62 MiB`** (`120,444 KiB < 128 MiB` host cap) in `7.94 s`
  - Isolated snapshot (`$HOME/.cache/aletheia-snaps/ground0_pr49_audit/`) verified **`0` git-blob-SHA mismatches**, **`0` SHA-256 mismatches**, `sha256sum -c --quiet SHA256SUMS` **`RC=0`**, locked `chmod -R a-w` during blinded review, restored to pristine git tree for offline replay, and **completely purged post-verdict** (`SNAPSHOT_REMOVED_OK`, `PARENT_DIR_REMOVED_OK`)

---

## 1. Verdict & Severity Summary

| Track | Verdict | BLOCKER (`B`) | MAJOR (`M`) | MINOR (`m`) | NIT (`N`) | Notes / Merge Readiness |
|---|---|:---:|:---:|:---:|:---:|---|
| **Blinded Reviewer (`vibe` / `mistral-large-4-0`, raw)** | `PASS_WITH_MINOR` | `0` | `0` | `1`* | `2` | *Sole blinded `MINOR` (`z > 2^84`) **refuted as false positive** (see §2.2) |
| **Blinded Reviewer (adjudicated valid)** | **`PASS_WITH_NITS`** | `0` | `0` | `0` | `2` | `1` false positive refuted; `2` valid nits confirmed (line offsets corrected) |
| **Combined Adjudicated (`VIBE-E43` = Blinded + Offline Source/0-Shared-Code/Replay)** | **`PASS_WITH_MINOR`** | **`0`** | **`0`** | **`3`** | **`4`** | **Safe to merge** (`0` blockers/majors; all 3 pillars mathematically airtight; 3 non-blocking `README.md` prose/terminology slips) |

All three mathematical pillars in `Foundation-0/ground0#49` pass blinded review, independent full-source inspection, zero-shared-code re-derivation, C11 `-O2` & ASan/UBSan replay, 3-mode Python isolated parity, `18/18` mutation kill verification, `aletheia audit-check`, and `8/8` live GitHub Actions CI checks with **`0` Blockers and `0` Majors**:
- **Pillar A (`d = 3..24` Kissing-Number Atlas):** Exact unit-normalized Gegenbauer recurrence (`P_k^{(d)}(1) = 1`), `c_0 = 1`, `c_k >= 0`, exact polynomial identity `-f_d(t) == C*F(t) + R(t)` (`R = 0` on `21/22` dimensions; degree-6 even residual with `R_0 = sum_{k>=1}|R_k|` on `d = 3`), independent square-free Sturm sign-variation + endpoint deflation + 31 interior samples in Python, and 512-limb (`16,384`-bit) zero-float C11 `BigInt`/`BigRat` verification. `d = 23` exact `f(1) = 10218600579671656674655850953249631918199783941311425708183921852522618750 / 79773019948689783662449551448785147972018182653862424181074174963059 ≈ 128095.94755525` rigorously tightens Odlyzko–Sloane's `128,096` LP rounding to `128,095`.
- **Pillar B (Bilinear Atlas, De Groote Gauge Descent & Mod-4 Farkas Duals):** All `6` `{-1, 0, +1}` integer schemes (`20,580` entries) and `9` `F_2` schemes (`33,380` entries; `53,960` total) verified cell-for-cell; all `5` mod-4 Farkas dual vectors (`43`, `33`, `237`, `33`, `237` distinct triple codes) recompute `cnt`/`delta` directly from the witness tensor and satisfy `y^T A = 0 (mod 2)` and `y^T b = 1 (mod 2)`. An independent 0-shared-code GF(2) Gaussian elimination confirmed `f2_344_r39_pre_degroote` IS unrestricted mod-4 liftable (`eq_rank=1406`) despite being support-preserving sign-lift obstructed (`43`-triple dual), whereas `f2_444_r47_sparse` (`eq_rank=1641`) and `f2_445_r63_sparse` (`eq_rank=2402`) are unrestricted mod-4 obstructed across their entire de Groote orbits.
- **Pillar C (Erdős–Straus Mod-840 Screen, Segmented Sieve & `u256` Top-5 Audit):** All 12 parametric mod-840 identities independently confirmed across 7 distinct shifts + smallest `n >= 2` (proving the degree-`<=5` polynomial identity for all `n >= 2` across `834/840` classes, leaving exactly `{1, 121, 169, 289, 361, 529}`). Segmented odd-only C11 sieve (`128 KiB` bitset, `9,591` base primes, deterministic 7-base Miller–Rabin valid `< 2^64`, overflow-guarded `u256` exact check) replayed live at `10^7` (`pi(10^7)=664579`, `0` failures) and `10^6` (`pi(10^6)=78498` under ASan/UBSan) plus `5x2` top-5 `u256` cross-check reaching `z = 20,676,627,694,009,069,708,375,788` (`85` bits, `> 2^84`, `4xyz` `173` bits).

---

## 2. Adjudicated Findings Table (Deduplicated, Line-Verified)

### 2.1 Confirmed Findings (`0B / 0M / 3m / 4N`)

| ID | Severity | Source | Location | Verified Evidence | Recommended Action |
|---|---|---|---|---|---|
| **m1** | **MINOR** | Independent source audit | `studies/frontier-math-certificates-w2/README.md:56` vs `src/flip_graph_w2.c:19, 129` | `README.md:56` states that `src/flip_graph_w2.c` packs each `(u_r, v_r, w_r)` into three **`uint64_t`** bitmasks, whereas `src/flip_graph_w2.c:19, 129` defines `MAX_ENTRIES 32` and `uint32_t v[3][MAXR]`. Sound for all atlas formats (`mn, np, mp <= 25 <= 32`), but inaccurate in prose. | Change `uint64_t` to `uint32_t` in `README.md:56`. |
| **m2** | **MINOR** | Independent source audit | `studies/frontier-math-certificates-w2/README.md:5, 19` *(and PR body)* | Two mathematical terminology slips in prose (neither affects any verifier): (a) `README.md:19` calls `P_k^{(d)}(t)` `"the monic Gegenbauer polynomials"`, contradicting `README.md:13` (`P_k^{(d)}(1) = 1`, unit-normalized and non-monic for `k >= 2`); (b) `README.md:5, 19` describe the `d = 3` residual `R(t)` as an `"exact diagonally dominant rational quadratic form"`, whereas `R(t)` in `kissing_atlas_d3_24.json` (`lenR=7`, nonzero degrees `{0, 2, 4, 6}`, `R_0 - sum_{k>=1}|R_k| = 0`) is a **degree-6 even residual polynomial** certified nonnegative on `[-1, 1]` by `R_0 >= sum_{k>=1}|R_k|` (accurately stated in `src/kissing_exact_check_w2.c:14`). | Replace `"monic"` with `"unit-normalized"` at `README.md:19`, and replace `"diagonally dominant rational quadratic form"` with `"diagonally dominant even rational polynomial (R_0 >= sum_{k>=1}|R_k|)"` at `README.md:5, 19`. |
| **m3** | **MINOR** | Independent source audit | `studies/frontier-math-certificates-w2/README.md:65, 78–79`; `certificates/bilinear_atlas_w2.json` (`notes`) | `README.md:65` introduces the pre-de-Groote `<3,4,4>` (`R = 39`) scheme as having `486` NNZ (`f2_344_r39_pre_degroote`), then immediately states de Groote descent cut `<3,4,4>` from `600 -> 297` NNZ (`-50.5%`, repeated at `README.md:79` and `bilinear_atlas_w2.json` notes) without clarifying the relationship between the `600`-NNZ initial raw seed and the `486`-NNZ archived pre-gauge witness. | Clarify `600` (raw starting seed) -> `486` (archived pre-gauge representative) -> `297` NNZ (post-de-Groote gauge descent). |
| **N1** | **NIT** | **Both** (Blinded `NIT-1` + Independent) | `src/flip_graph_w2.c:523, 1350–1363, 1453–1477, 1501–1523` *(blinded cited L1592–1606)* | `parse_i64` (`L1350–1363`) accumulates digits in `uint64_t` without overflow detection; `parse_u32_vec_dyn` (`L1453–1477`) and `parse_bitmask_terms` (`L1501–1523`) cast `int64_t` to `uint32_t` without checking `v > UINT32_MAX`; `verify_mod4_dual_cert` (`L523`) casts `(int)code >= total_eqs` (a malformed `code >= 0x80000000u` would pass as negative and trigger UB shift `1u << a`). Unreachable on the verified atlas; hardening only. | Guard `parse_i64` against `INT64_MAX` overflow, check `v <= UINT32_MAX` before narrowing, and compare `code >= (uint32_t)total_eqs` unsigned. |
| **N2** | **NIT** | **Both** (Blinded `NIT-2` + Independent) | `README.md:95` vs `src/erdos_straus_10e10.c:219` *(blinded cited README:108, c:208)* | `README.md:95` describes the `128 KiB` bitset as `"covering 2,097,152 integers per segment"`. While true as an integer span, the bitset stores `1,048,576` odd integers (`SEG_BITS = 131072 * 8`). | Clarify `"1,048,576 odd integers (spanning 2,097,152 consecutive integers) per segment"`. |
| **N3** | **NIT** | Independent source audit | `README.md:3` vs `src/flip_graph_w2.c:606`, `src/erdos_straus_10e10.c:265, 395, 405, 421` | `README.md:3` states `"no floating-point operations in any verifier"`, while `flip_graph_w2.c` and `erdos_straus_10e10.c` use `double` strictly for wall-clock timing/rate telemetry (already disclosed in source headers; `0` floats in any math/decision path; `kissing_exact_check_w2.c` and both `.py` files have `0` floats anywhere). | Qualify `README.md:3` to `"no floating-point operations in any mathematical or verification path"` (matching the C headers). |
| **N4** | **NIT** | Independent source audit | `src/kissing_exact_check_w2.c:514, 547–548, 562–563`; `python/verify_frontier_w2.py:349–364, 609–617`; `src/erdos_straus_10e10.c:340` | Defense-in-depth hardening opportunities (none affect shipped valid certificates): (a) C11 kissing check verifies `f1_sum < ub + 1` (sound upper bound) without lower floor `ub <= f1_sum` or `INT64_MAX` guard on `ub + 1`, and `find_matching_brace` ignores `\"` escapes; (b) neither Z-scheme verifier explicitly checks entries lie in `{-1, 0, +1}` despite `"coeff_alphabet": [-1, 0, 1]` (all `6` shipped Z schemes independently verified strictly in `{-1, 0, +1}`); (c) `verify_pillar_c:609–617` samples `2` shifts (`mult in (1, 2)`) per mod-840 residue class rather than a `7`-point/symbolic check for a degree-`<=5` identity (independently verified across `7` shifts + smallest `n >= 2`); (d) `erdos_straus_10e10.c:340` `memcpy(&word, g_seg + (w << 3), 8)` assumes little-endian byte order. | Add lower-bound check + alphabet `{-1,0,+1}` assertion + 7-point mod-840 check + endian-neutral word load in a future polish pass. |

### 2.2 Refuted Blinded Finding (`1` False Positive)

| Blinded Finding | Blinded Severity | Blinded Claim | Adjudication & Exact Verification Proof |
|---|---|---|---|
| **Blinded `MINOR-1`** | `MINOR` -> **REFUTED (`FALSE_POSITIVE`)** | Claimed `"denominators z > 2^84"` (`PR_SUMMARY.md:24`; `README.md:7, 120`) is numerically false because `"largest z in erdos_straus_10e10_receipt.json:23 is 435373276928620382567880 ≈ 2^78.5"`. | **REFUTED.** In `certificates/erdos_straus_10e10_receipt.json:23` and `README.md:120`, the third top-5 witness **`p = 8,289,804,121`** (`p mod 840 = 361`, `x_offset = 71`) has exact **`z = 20,676,627,694,009,069,708,375,788`** (`85` bits; **`z / 2^84 = 1.068957 > 1`**; `4xyz` is `173` bits; `4xyz == p(yz + xz + xy)` holds exactly). The blinded reviewer accidentally read the 24-digit `z` from the preceding row (`line 22`, `p = 9,018,577,681`, `z = 435,373,276,928,620,382,567,880`, `79` bits). Thus `z > 2^84` is **100% true**. |

---

## 3. Cryptographic File Manifest & Blinded Read Coverage (`12` PR Files + `2` Staging Helpers)

Verified `0` git-blob-SHA mismatches against PR head `9ae96135a7a83f8aaf405eda965f3d9482b8ce77` and `sha256sum -c --quiet SHA256SUMS` (`RC=0`, `0` missing, `0` mismatches):

| File Path | Status | Lines | Bytes | Git Blob (12) | SHA-256 (16) | Blinded `read_file` Calls & Coverage |
|---|---|--:|--:|---|---|---|
| `.github/workflows/frontier-math-w2.yml` | Added | 28 | 714 | `5c8c43c483da` | `d00c166df600af4a` | `1` call: `L1–28` (`100%`) |
| `SHA256SUMS` *(diff staged as `SHA256SUMS_DIFF.patch`)* | Modified | 576 *(26 diff)* | 70,438 | `1ecca74197c1` | `75b892a8a778e61c` | `1` call: `L1–26` (`100%` of diff) |
| `studies/frontier-math-certificates-w2/README.md` | Added | 147 | 18,371 | `73977f48ceaf` | `fd82cc411e0e6695` | `1` call: `L1–147` (`100%`) |
| `studies/frontier-math-certificates-w2/check.sh` | Added | 75 | 3,628 | `4d85b4c9afeb` | `57f22778ddae269a` | `1` call: `L1–75` (`100%`) |
| `studies/frontier-math-certificates-w2/python/verify_frontier_w2.py` | Added | 682 | 24,452 | `ee5928f4fcb1` | `89e73eb35a63eed1` | `3` calls: `L1–240, 241–480, 481–682` (`100%`) |
| `studies/frontier-math-certificates-w2/python/mutation_suite_w2.py` | Added | 182 | 7,284 | `d5d05068f72b` | `cab694ba145cd301` | `1` call: `L1–182` (`100%`) |
| `studies/frontier-math-certificates-w2/src/kissing_exact_check_w2.c` | Added | 721 | 22,338 | `a9af07db0285` | `797bb521fd97e1e6` | `3` calls: `L1–245, 246–490, 491–721` (`100%`) |
| `studies/frontier-math-certificates-w2/src/flip_graph_w2.c` | Added | 1,758 | 66,789 | `59b4c5f8e679` | `36ce88217552e8ed` | `5` calls: `L1–360..1441–1758` (`100%`) |
| `studies/frontier-math-certificates-w2/src/erdos_straus_10e10.c` | Added | 482 | 17,829 | `5225589072ed` | `9da04c172e2df147` | `2` calls: `L1–241, 242–482` (`100%`) |
| `studies/frontier-math-certificates-w2/certificates/erdos_straus_10e10_receipt.json` | Added | 27 | 1,175 | `b2ed9db7b6f1` | `710563e67a697edd` | `1` call: `L1–27` (`100%`) |
| `studies/frontier-math-certificates-w2/certificates/kissing_atlas_d3_24.json` | Added | 2,944 | 56,094 | `606637248fac` | `76af650e2b49e8d7` | `5` slices (`454 L`: `d=3, 13, 22–24`) + `100%` offline machine-parsed |
| `studies/frontier-math-certificates-w2/certificates/bilinear_atlas_w2.json` | Added | 17,096 | 222,374 | `97263c891fd5` | `77a108d634038ed2` | `13` slices (`896 L`: Z, F2 & all 5 duals) + `100%` offline machine-parsed |
| `PR_SUMMARY.md` *(temporary staging summary)* | Helper | 28 | 3,967 | — | — | `1` call: `L1–28` (`100%`) |

- **Total Blinded Tool Telemetry:** `38` completed `file_system.read_file` calls (`13/13` unique target files read) + `2` denied `file_system.bash` calls (`approvalType: never`), `0` write/edit calls.

---

## 4. Independent Offline Replay, Parity & Hygiene Verification

Executed against the pristine checkout (`git status --short` empty, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):

1. **Full 5-Stage `check.sh` Replay:** `RC=0` (`ALL_FRONTIER_MATH_W2_CHECKS: PASS`) in **`7.94 s`**, peak child RSS **`117.62 MiB`** (`120,444 KiB < 128 MiB`):
   - C11 `-std=c11 -O2 -Wall -Wextra -Werror` & `-fsanitize=address,undefined` builds compiled with `0` warnings and `0` sanitizer alerts.
   - `kissing_exact_check_w2` (`-O2` & ASan/UBSan): `KISSING_C11_512LIMB_VERIFIED: dims=22/22 | d=3..24_complete=1 | zero_floats=1 | status=PASS`.
   - `flip_graph_w2` (`-O2` & ASan/UBSan): `6/6` `Z` schemes (`20,580` entries) + `9/9` `F_2` schemes (`33,380` entries) + `5/5` mod-4 Farkas dual certs (`43, 33, 237, 33, 237` triples) `PASS`.
   - `erdos_straus_10e10`: live `10^7` (`-O2`, `pi(10^7)=664579`, `0` failures), live `10^6` (ASan/UBSan, `pi(10^6)=78498`, `0` failures), and `P5_C11_U256_PARITY: checked=5x2 status=PASS`.
2. **Explicit 3-Mode Isolated Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `python/verify_frontier_w2.py`: `parity=True`, `rcs=[0, 0, 0]`, `stderr=[0, 0, 0]`, stdout `sha256:668e0f9b18d18da3` (`verdict=PASS`, `zero_floats=true`).
   - `python/mutation_suite_w2.py`: `parity=True`, `rcs=[0, 0, 0]`, `stderr=[0, 0, 0]`, stdout `sha256:b88e700b8f49dfde` (`18/18` killed, `0` escaped).
   - `scripts/verify_ground0.py`: `parity=True`, `rcs=[0, 0, 0]`, `stderr=[0, 0, 0]`, stdout `sha256:2622b8c7e5a83829`.
   - `__pycache__` / `*.pyc` count after all runs: **`0`**.
3. **Zero-Shared-Code Independent Mathematical Re-Verification:**
   - **GF(2) Unrestricted Mod-4 Liftability:** Standalone Gaussian elimination over `F_2` independently confirmed:
     - `f2_344_r39_pre_degroote`: `liftable=True` (`eq_rank=1406`) — proves non-invariance of support-preserving sign-liftability under de Groote transformations.
     - `f2_344_r39_sparse`: `liftable=True` (`eq_rank=1422`).
     - `f2_444_r47_sparse`: `liftable=False` (`eq_rank=1641`) — orbit-wide obstruction confirmed independently.
     - `f2_445_r63_sparse`: `liftable=False` (`eq_rank=2402`) — orbit-wide obstruction confirmed independently.
   - **Mod-840 Symbolic Coverage:** Verified all `834` covered residue classes across `7` shifts (`k = 1..7`) plus smallest `n >= 2` (`k = 0`), proving all degree-`<=5` identities hold universally for all `n >= 2` and leave exactly `{1, 121, 169, 289, 361, 529}`.
   - **Kissing Boundary Checks:** Independently confirmed all `22` `Approx. f(1)` values match exact `Fraction` sums in `kissing_atlas_d3_24.json`, `d = 23` exact floor `= 128095` (`frac_part = 0.94755525`, `decl_match=True`), and `d = 3` residual `R(t)` has `lenR = 7`, nonzero degrees `{0, 2, 4, 6}`, and `R_0 - (|R_2|+|R_4|+|R_6|) = 0`.
   - **Top-5 Erdős–Straus Exact Check:** All `5/5` satisfy `4xyz == p(yz+xz+xy)` and `x_offset == x - ceil(p/4)` exactly, with `p = 8,289,804,121` reaching `z = 20,676,627,694,009,069,708,375,788` (`85` bits, `> 2^84`, `4xyz` `173` bits).
4. **AST, Duplicate-Key & Public Hygiene Gates:**
   - Python AST scan (`verify_frontier_w2.py`, `mutation_suite_w2.py`): `0` float literals, `0` `float()` calls, `0` bare `assert`s.
   - JSON duplicate-key check across all 3 JSON certificates: `0` duplicate keys.
   - Regex hygiene scan across all 11 added files: `0` host home paths, `0` internal IDs, `0` AI/vendor names, `0` secret tokens.
   - `aletheia audit-check --safety-scan --include-host-hygiene` on `studies/frontier-math-certificates-w2/` (`10` files) and `.github/workflows/frontier-math-w2.yml` (`1` file): both **`PASS`** (`0` leaks, `0` CRLF, `0` pycache, `0` bare asserts, `0` safety/path/symlink findings).
   - **Law-4 Novelty & Scope Honesty (`N0`/`N1`):** Cleanly scoped throughout — acknowledges Odlyzko–Sloane (1979), Bachoc–Vallentin / Mittelmann–Vallentin / Machado–Oliveira Filho 3-point SDP bounds, Musin (2008), Schütte–van der Waerden (1953), AlphaTensor (2022) `47`/`63`, Kauers–Moosbauer (2023) `38`/`47`/`62`, AlphaEvolve (2025) `48`, and Salez (2014) `10^17`; clearly distinguishes CI live `10^7` replay vs receipt-verified `10^10` run.

---

## 5. Snapshot Cleanup Receipt

Post-verdict, `$HOME/.cache/aletheia-snaps/ground0_pr49_audit/` was unlocked (`chmod -R u+w`), recursively deleted (`rm -rf`), and its parent directory `$HOME/.cache/aletheia-snaps/` removed if empty (`SNAPSHOT_REMOVED_OK`).
