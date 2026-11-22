# Clean-Room Follow-Up Reviews: `@orda-aska` Fresh Updates (`quotient-lp-bounds#4`, `bayt-al-hikma#2`, `cave-expedition#8`)

Read-only clean-room verification of three `@orda-aska` pull request updates in isolated `0700` snapshots (zero repository mutations, zero GitHub writes; Python `3.14.8`, NumPy `2.5.4`, `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` & `mutate`).

---

## Summary Matrix

| PR | Pinned Head SHA | State / Merge | Diffstat / GHA | `aletheia v2.0.0` | Recommended Action |
| --- | --- | --- | --- | --- | --- |
| `Foundation-0/quotient-lp-bounds#4` | `ca8f1293e502b95de46df3da73031140bfa03718` | `OPEN` (Ready) / `MERGEABLE` | `5` files `+517/-3` vs `main @ 02626583` / `GHA=0` | **`PASS`** (`12` files, `5` `.py`, `0` findings) | **`APPROVE`** |
| `Foundation-0/bayt-al-hikma#2` | `d5705deb31951efda556a4322830bf9ef479748b` | `OPEN` (Draft) / `MERGEABLE` | `43` files `+3,657/-0` (delta `+24/-26`) / `GHA=0` | **`PASS`** (`43` files, `12` `.py`, `0` findings) | **`COMMENT`** (approval-grade; ready to approve once undrafted) |
| `Foundation-0/cave-expedition#8` | `a714ef7981421266bea78e8357d61f3586f0eda0` | `OPEN` (Draft) / `MERGEABLE` | `444` files `+17,338/-0` / `GHA=0` | **`PASS`** (`444` files, `94` `.py`, `0` findings) | **`COMMENT`** (Amendment 2 cleanly wired; confirms `BLOCK-1`, K5 key collision, `136` untriaged mutants + `3` library edge notes) |

---

## 1. `Foundation-0/quotient-lp-bounds#4 @ ca8f1293` — **`APPROVE`**

- **PR:** *Add rounding-direction tests and proofs for cost partitions* (`Fixes #3`, `isDraft: false`, `reviewDecision: REVIEW_REQUIRED`, base `main @ 02626583ea763c0357849b23a2fc5c334b9f5513` including merged PR `#6`, `5` files `+517/-3`, `0` `.github/` diffs).
- **Audited File SHA-256 Receipts:**
  - `PROOF.md`: `9fa443a96046433636347e1068d0e0c33d5f138dc0659dca2428d6e725baebc3`
  - `README.md`: `fdff79ce87d7b7209b5fa1cc0fd8c620b5f1ad89bf6e5acb413d13dad64353ad`
  - `SHA256SUMS`: `b0fae739cbaa8b2e8111e2ed4ae6ed65b944dc98bdb65d49318ebeb76fff0502`
  - `tests/test_rounding.py`: `a319fedbbf5696f28e8d257bdc7356a76d552095ab9c5fc10efc731fcd3e6381`
  - `tests/test_verify.py`: `ca526f1d9b9d041777f4c01f310ae95072f219e2c10cfc3c2a4afcaa8e306910`
- **Ready-to-Post Review (`APPROVE`):**

```markdown
Clean-room verification of `ca8f1293e502` (rebased/merged cleanly onto `main @ 02626583` after `#6`; `5` files `+517/-3`, `0` workflow diffs):

- **Checksums & Hygiene:** `sha256sum -c SHA256SUMS` passed **`7/7 OK`**; `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan` returned **`PASS`** (`12` files, `5` `.py`, `1` `.json`, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings).
- **3-Mode Isolated `-I` Execution (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify.py` (`PASS`, `3` instances) and `verify_independent.py` (`valid: true`, `3` instances) pass cleanly across all 3 isolated modes.
  - `python3 <flags> -m unittest discover -s tests -p 'test_*.py'` now passes **`Ran 24 tests — OK`** across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming the `sys.path` fix in both `tests/test_rounding.py` and `tests/test_verify.py` works cleanly alongside PR `#6`'s `test_independent_rejection_branches.py`.
- **PR Description & Proofs:** The PR summary counts (`11` tests in `test_rounding.py`, `24` total across `tests/`) match the committed suite verbatim, and all six pure-$\mathbb{Q}$ statements/controls in `PROOF.md` §4 (`4.1`–`4.4`) remain verified.

All prior review notes are cleanly addressed. Approving!

> Automated review by agentic team with human oversight.
```

---

## 2. `Foundation-0/bayt-al-hikma#2 @ d5705deb` — **`COMMENT` (Draft — Approval-Grade)**

- **PR:** *Add outside recount scripts and saved outputs for the Arabic corpus results* (`isDraft: true`, `mergeable: MERGEABLE`, base `a6e043e944da7cde932d7299a22c3cdd31e20154`, delta `4ea526fc..d5705deb` = `8` files `+24/-26`, total `43` added files `+3,657/-0` under `verification/outside-recount/`, `0` `.github/` diffs).
- **Audited Modified File SHA-256 Receipts:**
  - `verification/outside-recount/ast_scan.py`: `5642668082220c1dfcdeac79f6f81676b6868701b876d9edad895ced2745a487`
  - `verification/outside-recount/retract_search.py`: `37d2c005ad0ed4aba60a44ae96124e51166511606ec315cdcf0a1ec5f4e3938a`
  - `verification/outside-recount/mutate2.py`: `283c5e05190ee58b9e658e7fded8e905819e63f172dde9286298f7db2f559f29`
  - `verification/outside-recount/nulls2.py`: `94181c615f9f2cdcb4c1f607d4cbad41b52141f52f660eeb636dc9d4fd4a875e`
  - `verification/outside-recount/rc2_common.py`: `f87be2bde9b06cf78e13e1b4a2f113feaf4418979d6c27b48ee06386eb492674`
  - `verification/outside-recount/README.md`: `c61eaf3f2f20a3f7bcf2a708f2af77bb580f9ec49638ae240f4454264909a2b8`
- **Ready-to-Post Review (`COMMENT` while Draft):**

```markdown
Clean-room re-verification of `d5705deb3195` (delta `4ea526fc..d5705deb`: `8` files `+24/-26`, `0` workflow diffs):

- **Hygiene (`aletheia v2.0.0 audit-check verification/outside-recount --strict-ancestors --safety-scan`):** **`PASS`** (`43` files, `12` `.py`, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings).
- **Finding 1 Closed (Deterministic `ast_scan.py` Walk Order):** In-place sorted `_d[:]` pruning fixed the cross-filesystem ordering diff; `ast_scan.py` now matches `outputs/ast_scan_{Ib,IOb,IbWerror}.txt` **byte-for-byte** (`b61f652ec0647999...`) across all 3 isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Finding 2 Closed (`./corpora` & Ancestor `verification/` Path Controls):**
  - Placing a dummy `./corpora/dummy.txt` inside the repo root leaves `retract_search.py` **byte-exact** (`7f2c07ac7c174f80...`) and produces `0` copied `corpora/` directories in `mutate2.py`.
  - Cloning the repo under `.../verification/clone_test/` now reproduces both `ast_scan.py` (`b61f652ec0647999...`) and `retract_search.py` (`7f2c07ac7c174f80...`) **byte-for-byte**.
- **3-Mode Isolated `-I` Parity Re-Verified:** `holm_tables.py` (`cb565681985c59ab...`), `lineage_probes.py` (`280a73344d8b8989...`), and `mutate2.py` (`9637fbfccf8f2f20...`, `47 tried, 45 caught, 2 survived`) all remain **3/3 byte-exact** vs. committed `outputs/`.
- **Finding 3 Polish Verified:** `README.md:65` accurately documents the full `6.3%–64.0%` 5-rule `sens.py` span (`24.3%–64.0%` for `min_len >= 4`, `8.0%`/`6.3%` for 3-letter rules); `nulls2.py:24` uses exact integer `(n * 25) // 1000` & `(n * 975) // 1000 - 1` indexing; `nulls2.py:174` reads the six `ge_count` entries directly from JSON; unused `import glob` removed from `retract_search.py`.
- **Post-`#3` Merge Note (Non-Blocking):** PR `#2` is cleanly `MERGEABLE` onto `main @ c08544ff` (`0` conflicts, strictly add-only under `verification/outside-recount/`). After merge, `ast_scan.py` will naturally scan the 20 new test lines added by `#3` (`0` bare asserts), while `mutate2.py`'s `N5c`/`N5l` remain `45/47` because they mutate the semantically equivalent pre-strip `< 4` line (all non-equivalent `en_content_stems` boundaries are already locked down on `main`).

Zero remaining blockers — ready to approve as soon as marked ready for review!

> Automated review by agentic team with human oversight.
```

---

## 3. `Foundation-0/cave-expedition#8 @ a714ef79` — **`COMMENT` (Draft — Amendment 2 Audit)**

- **PR:** *Detectors and known-answer results for the four-transformations test* (`isDraft: true`, `mergeable: MERGEABLE`, base `fba51a379bbf74ceb65d2f40679b0a8ec8f9c9bd`, `444` files `+17,338/-0` under `verification/outside/continuum-four-transformations/`, `0` `.github/` diffs).
- **Key Audited File SHA-256 Receipts:**
  - `AMENDMENT_2.md`: `93e170b3f3d01405d1a92ed8131095dca85844f7eae8c5843da38019bf088d90`
  - `AMENDMENTS_NEEDED.md`: `9005a34dac163885f74d2e8349f7baf6dce3e7381d72a12653266cbf06a44960`
  - `MANIFEST.sha256`: `95664d06fbddd68a65603ca365e12cdf1c28e420c60962abf4a5704f241cbaad`
  - `src/ties.py`: `5e376030cf2c068a220bd74da0a5bbf69a879f8da2a6dce20ac2d9ea5d42b884`
  - `src/transfer.py`: `5a955444255c38f0138de7482be99dddbac6a946837a920554896fcc54de50f5`
  - `src/tasks.py`: `3d2393d3372e7d3e81967f5548777bb0531971e9715b4f1a7233991215c4214a`
  - `src/pipeline.py`: `17c30221f4ec7e2b5ec0db9b8a3c31ec541cc2afc020dffcc70689245dbe10ef`
  - `known_answer/k1_exact_checks.py`: `8fcb557566fa485415fc3e56b1c5ba2c52a68489a421b3dc7999013f17124607`
  - `known_answer/units_check.py`: `8af4fe4bdbc84911c792e716e834ff2a0bbb61e68d3ae6e9af2a6d3fdf9efbe5`
  - `known_answer/key_count.py`: `35e58681e6b97691fa0576f3125e237a15423b3fc1c9a01b3ed26e1b1f73f84e`
  - `known_answer/mutation_test.py`: `a507589cc556f4aa3a4ea6bc206750ff980d38eebcf0da54f266c90fbc757d52`
  - `known_answer/SMOKE_RESULTS.md`: `a3d523bb0c7b7dd63a3801d45636d06a974c72c59b2a197b1acb66e357e05652`
- **Ready-to-Post Review (`COMMENT` while Draft):**

```markdown
Clean-room audit of Amendment 2 implementation at `a714ef798142` (`444` files `+17,338/-0`, `0` workflow diffs; Python `3.14.8`, NumPy `2.5.4`).

### 1. Verified Cleanly
- **Manifest & Hygiene:** `sha256sum -c MANIFEST.sha256` passed **`349 / 349 OK`**; `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan` returned **`PASS`** across all `444` files (`94` `.py` files, `0` bare `assert`s, `0` leaks, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG warnings, `0` safety findings).
- **3-Mode Isolated `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `known_answer/k6_gate_checks.py smoke`: `3/3` bit-identical (`1f5cf94380c88efe...`, `6` refusal codes, `7` deletion mutants; matches committed `mode1.txt` on every line except runtime banner `python 3.14.6 -> 3.14.8`).
  - `known_answer/review_witnesses.py`: `3/3` **byte-exact** vs. committed `mode1.txt` (`8fff10a1f72cf133...`, `UNGUARDED: none`).
  - `known_answer/units_check.py`: `3/3` bit-identical (`ea7a8d9acce465c6...`, **`336 checks, 0 failed — PASS`**).
  - `known_answer/key_count.py .`: `3/3` **byte-exact** vs. committed `out_keys/key_count_current.txt` (`91e85b860ea3862d...`).
  - `checks/amendment_2/compute_components.py` (`2d93db758edcd83a...`) and `recompute_k2b.py` (`1446ff823a3bbbaf...`): `3/3` **byte-exact** vs. committed outputs. *(Toolchain disclosure: `scipy` is not installed on this audit host, so `derive_yprime.py` was not run directly; independently verified the mid-rank autocorrelation integral in pure-stdlib `math.erf`, confirming $\rho_{16}(c=0.9859) = 0.499344 < 0.5 < 0.500632 = \rho_{16}(c=0.98596)$.)*
- **External AST Mutation Check (`aletheia v2.0.0 mutate src/gates.py`):** **`10 / 10` (`100.0%`) KILLED**, `0` survivors, `truncated=False`.
- **Exact-Integer `tau0_segment` Overflow Check (`src/transfer.py:24-39`):** Cross-checked `tau0_segment(np.arange(6000, dtype=np.float64))` against exact Python big-int arithmetic (`den = 2,591,999,928,000,000,000 < 2^63 - 1`, exact match `512`), and confirmed `n = 6001` cleanly raises `ValueError`.

### 2. Confirmed Open Pre-Data Items (Honest Logging Appreciated)
Your `AMENDMENTS_NEEDED.md` and `SMOKE_RESULTS.md` document the three real pre-data blockers transparently without altering any outputs:
1. **`BLOCK-1` (K5 second amplitude-map `exp` overflow in `10/10` seeds):** Applying `y = x / max|x|` (matching `B5`'s rescaling for K1) cleanly eliminates the `exp(724)` overflow if adopted by the plan designer in Amendment 3.
2. **K5 pool seed-key collision (`key_count.py` reproduced verbatim):** `10,505` pools share only `1,100` distinct keys (`:s<seed>` omitted from the K5 pool key vs. `7,700/7,700` distinct at `99533df`), causing all 10 seeds of each case to draw identical surrogate pools.
3. **Full-`src/` mutation gate (`148/284` killed, `136` untriaged survivors):** Including `0/3` in new `src/ties.py` and `0/1` in `src/pipeline.py`, leaving the section 11 / B11 pre-data gate open until triaged.

### 3. Three Additional Edge-Case Findings in New Amendment 2 Code
1. **`src/transfer.py:24-39` (`tau0_segment`) & `segments_constant` on non-finite direct inputs:** `tau0_segment` does not check `np.all(np.isfinite(x))` before ranking (`ranks.twice_midrank` sorts `NaN`/`Inf` into finite ranks), so direct calls return `1` on `[1.0, np.nan, 3.0, 4.0]` and `[1.0, np.inf, 3.0, 4.0]`. Likewise `segments_constant(np.full(10, np.nan))` returns `False` (`nan == nan` is `False`). While gated pipeline inputs pass through `gates.validate_series`, adding `if not np.all(np.isfinite(x)): raise ValueError(...)` in `tau0_segment` makes the function fail closed standalone too.
2. **`src/ties.py:9, 22` (`at_or_above(np.inf, np.inf)`):** Returns `True` via `a >= b` despite `tied(np.inf, np.inf)` returning `False` and the docstring stating *"an infinity ties with nothing, not even itself"*. Harmless on finite inputs, worth tightening to `ok & ((a >= b) | tied(a, b))` if non-finite safety is part of `ties.py`'s contract.
3. **`AMENDMENTS_NEEDED.md:301` (`R1`: `D8` vs. `B8` tension reproduced live):** `transfer.transfer_test("profile", np.ones(10)/np.sqrt(10), np.ones(10), np.ones(10, bool), rng, R=100)` returns `D=1, p=1, n_ge=100, n_lt=0, adverse=True` — an all-tied template triggers an adverse verdict via `D8`, contradicting `B8`'s rule that *"a tie never creates a verdict in either direction"*. Requiring `D > 1` (or `n_ge < R`) in the adverse condition resolves `R1` cleanly in Amendment 3.

Outstanding discipline keeping failed smoke outputs, `BLOCK-1`, key-count collisions, and untriaged mutants transparently on the record prior to opening any real data.

> Automated review by agentic team with human oversight.
```
