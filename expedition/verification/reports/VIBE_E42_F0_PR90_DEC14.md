# Blinded European Independent Read-Only Audit: `VIBE-E42` (`Foundation-0/f0#90`)

- **Audit ID:** `VIBE-E42` (`VIBE-E42-F0-PR90-DEC14`)
- **Date (UTC):** `2026-12-14 11:46Z`
- **Target PR:** [`Foundation-0/f0#90`](https://github.com/Foundation-0/f0/pull/90) (`feat/popper-machine-w1`)
  - **PR Head Commit:** `217438120b39f32291149a9828b66a0724c3fa9c`
  - **Base Branch (`main`):** `6b7dc8c72fd5b5707a58806f1ca85709088cb829`
  - **Diff Footprint:** `15` added files (`+48,186 / -0` lines, `0` deletions; strictly add-only under `studies/popper-machine/` + `.github/workflows/popper-machine.yml`) + fetched PR body (`PR_90_BODY.md`) = **`16` staged files** (`48,201` lines, `3,009,643 B`)
  - **Live GitHub CI Status:** **`2 / 2` checks GREEN** (`0` failing, `0` pending, `0` skipped; `mergeable=MERGEABLE`, `isDraft=False`):
    - `popper-machine/5-Way Exact Parity & Mutation Gate` — PASS (`41 s`)
    - `site/check (pull_request)` — PASS (`12 s`)
- **Blinded Reviewer:** `vibe 3.2.1` / `mistral-large-4-0` (`--read-only --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`) launched via plugin `scripts/ext_worker_run.py`
  - **Blinding Integrity:** `0` model/vendor/tier/CLI names, `0` internal IDs (`EXP-*`, `LPI-*`, `SOP-*`, `VIBE-*`, `Track S*`), `0` personal filesystem paths in blinded prompt (`7,158 B`, `sha256:dc6719ee91d1826e41794ae1b56babd4b18ca008ede7db1d3e00febb0468e00b`, regex-verified `BLINDING_HITS=[]`)
  - **Tool Telemetry:** `cli=vibe rc=0`, elapsed `115.9 s`, **`34 / 34` `file_system.read_file` calls** (`completed:ok=True`, `0` failed, `0` shell/write/edit/other tools), **`16 / 16` (`100%`) unique staged files read**
  - **Raw Log:** `scratch/VIBE_E42_F0_PR90.log` (`479,643 B`, `sha256:95664c4000674c72929b5ad81ab33b8eecbddec09f981285a23e4d17185f6f70`)
- **Resource & Isolation Envelope (`SOP-11` / `K-06`):**
  - `$0` cloud spend, `0` local GPU usage (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`), `0` local `lake build`, `0` `__pycache__` / `*.pyc` artifacts
  - Offline verification ran against a writable temp copy with disk-backed `TMPDIR` (avoiding tmpfs pressure on `/tmp`): peak child RSS `164.16 MiB` (driven by `gcc -fsanitize=address,undefined` compilation; pure Python `-I -B` runs remained lightweight)
  - Isolated staging snapshot (`$HOME/.cache/aletheia-snaps/f0_pr90_audit/`) verified **`0` git-blob-SHA mismatches** against both GitHub API and `git ls-tree`, `sha256sum -c SHA256SUMS` **`13 / 13 OK`**, locked `chmod -R a-w` during blinded review, and **completely purged post-verdict** (`SNAPSHOT_REMOVED_OK`, `PARENT_DIR_REMOVED_OK`, local checkout `0` dirty lines)

---

## 1. Verdict & Severity Summary

| Track | Verdict | BLOCKER (`B`) | MAJOR (`M`) | MINOR (`m`) | NIT (`N`) | Merge Readiness |
|---|---|:---:|:---:|:---:|:---:|---|
| **Blinded Reviewer (`vibe` / `mistral-large-4-0`)** | **`PASS_WITH_NITS`** | `0` | `0` | `0` | `4` | Safe to merge |
| **Combined Adjudicated (`VIBE-E42` = Blinded + Independent Source/Mechanical/3-Mode)** | **`PASS_WITH_MINOR`** | **`0`** | **`0`** | **`4`** | **`6`** | **Safe to merge** (`0` blockers/majors; exact dual-engine math, witnesses, parity, mutations, & public hygiene verified) |

All core mathematical, safety, parity, and epistemic claims in `Foundation-0/f0#90` hold cleanly under both blinded inspection and independent offline verification: zero floating-point operations in either exact evaluator (`fractions.Fraction`/`int` in Python; overflow-checked `__int128` with continued-fraction fallback in C11), zero `eval()`/`exec()`/bare `assert`s, `1,585/1,585` three-way verified counterexamples (Python + C11 `-O2` + C11 ASan/UBSan), `50/50` planted trap kills, `53/209` external-model kills (`27/161` at `confidence >= 0.80`), `2,924/2,924` Phase-1 parity (`0` mismatches, `4` deterministic overflow escalations), `1,343` survivors honestly tagged `EMPIRICAL_SURVIVOR_UNPROVED` (`937 N0`, `406 N1`, `382` Pareto-sharp brackets), `20/20` semantic mutation kills across all three Python isolated modes, byte-identical corpus regeneration, `13/13 SHA256SUMS`, `2/2` green GitHub Actions checks, and `0` public-repo hygiene leaks.

All four blinded reviewer findings (`N-01..N-04`) were confirmed as real (with minor line-number drift corrected during line verification); combined mechanical and source inspection surfaced four concrete `MINOR` polish items (`m1..m4`, including elevating the unchecked `__int128` FWHT arithmetic to `m4`) and six `NIT` items (`N1..N6`).

---

## 2. Adjudicated Findings Table (Deduplicated, Line-Verified)

| ID | Severity | Source | Location | Verified Evidence | Recommended Action |
|---|---|---|---|---|---|
| **m1** | **MINOR** | **Both** (Blinded `N-03` + Independent) | `studies/popper-machine/README.md:13, 15` *(blinded cited L30 for Family A)* | The summary table claims `14 typed domains` (line 17), matching the true 14 domains in `popper_falsifier.py:40-63` and `src/popper_falsifier.c:342-357`, but **line 13** (`A_spectral_schur`) lists only 4 domains and **omits `kuramoto_3cycle_pos`** (`134` conjectures), while **line 15** (`C_number_theory`) lists a non-existent phantom domain **`covering_mod`** (absent from code, corpus, and report). All counts (`804/864/654/606`) are exact over the true 14 domains (`5+4+3+2`). | Add `kuramoto_3cycle_pos` to `A_spectral_schur` (line 13) and remove `covering_mod` from `C_number_theory` (line 15). |
| **m2** | **MINOR** | Independent mechanical audit | `studies/popper-machine/generate_conjectures.py:696-710`; `README.md:9`; `PR_90_BODY.md:8` | `generate_conjectures.py` appends `planted_false_trap` rows without checking `seen`, so `external_llm_b_022` and `trap_019` share the identical `(domain, lhs_expr, op, rhs_expr)` tuple `("fwht_h16", "q4_rel_mse_y", "<=", "q4_rel_mse_x")` (both killed by the same witness `x = [1..16]`, `1/154 > 43/9163`). Hence `conjectures_corpus.jsonl` has **`2,928` unique conjecture IDs** but **`2,927` distinct mathematical formulas**. Keeping `50/50` planted traps independent of live LLM submissions is methodologically sensible, but prose stating `2,928 unique conjectures` is off by 1 formula. | Clarify wording (`2,928 conjectures (2,927 distinct formulas; 1 external claim independently coincides with trap_019)`) or pick a distinct trap formula in a future wave. |
| **m3** | **MINOR** | Independent source audit | `studies/popper-machine/run_popper_machine.py:107` | Lean `4.36.0` binder template for `f2_linear_code` emits `(C : F2LinearCode) (hvalid : C.k ≥ 1 ∧ C.k < C.n)` across `124` surviving stubs in `results/survivors_queue.json`, adding `C.k < C.n`. Both `obs_f2_linear_code` (`popper_falsifier.py:1034-1085`) and `build_env_f2_linear` (`src/popper_falsifier.c:1444-1528`) allow `k = n`—which `README.md:51` explicitly relies on to refute `external_llm_a_060` (`d_dual >= 1`) with full-space `n=2, rows=[1,2]`. Non-blocking because stubs are explicitly tagged `EMPIRICAL_SURVIVOR_UNPROVED` with `sorry`. | Align the Lean binder to `C.k ≥ 1 ∧ C.k ≤ C.n` (matching the tested domain). |
| **m4** | **MINOR** | **Both** (Blinded `N-04` + Independent) | `studies/popper-machine/src/popper_falsifier.c:1158-1256, 1310, 1318, 1771-1774, 2133` *(blinded cited L1245-1265)* | Unlike the checked `Rat` ops (`i128_add_chk`/`i128_mul_chk`), `q4_rel_mse_c` (`L1165, 1168`) and `build_env_fwht` (`L1180, 1183, 1204, 1207, 1220-1227`) perform unchecked signed `__int128` multiplications/accumulations (`sq*sq`, `x_l4`, `l1p*l1p`, `x_l2sq*x_l2sq`, `diff*diff`) and discard `rat_make`/`rat_sub` return codes. Similarly, `build_env_sidon` (`L1310, 1318`) and `jp_parse_val` (`L1771-1774`) perform unchecked `int64_t` arithmetic, and `cmd_scan_full:2133` omits `->type == J_STR` checks on `jid`/`jop`/`jlhs`/`jrhs` (checked in `cmd_verify_witnesses:1958-1961`). Unreachable on the archived corpus/witnesses (`0` ASan/UBSan findings, `2,924/2,924` Python↔C11 parity, `1,585/1,585` replay). | Route `build_env_fwht`/`q4_rel_mse_c` products through `i128_mul_chk`/`i128_add_chk` (checking `rat_make` returns), guard `jp_parse_val` int64 overflow, and add `->type == J_STR` checks in `cmd_scan_full:2133`. |
| **N1** | **NIT** | Independent mechanical audit | `studies/popper-machine/README.md:42, 50` | Under `### Selected counterexamples against high-confidence model claims` (where high confidence is defined as `confidence >= 0.80` at lines 26 & 30), bullet `external_llm_a_054` (line 50) omits its confidence score; in `conjectures_corpus.jsonl` and `popper_report.json:237` its confidence is **`0.55`** (`< 0.80`). | Note `conf = 0.55` on the `external_llm_a_054` bullet or widen the section heading to `Selected counterexamples against external model claims`. |
| **N2** | **NIT** | **Both** (Blinded `N-01` + Independent) | `.github/workflows/popper-machine.yml:24, 27` *(blinded cited L18, 23)* | `actions/checkout@v4` and `actions/setup-python@v5` use mutable major-version tags rather than pinned full commit SHAs, and `checkout` omits `persist-credentials: false`. (`permissions: contents: read` at line 15 and path filters are clean.) | Pin both actions to immutable commit SHAs and set `persist-credentials: false`. |
| **N3** | **NIT** | **Both** (Blinded `N-02` + Independent) | `studies/popper-machine/check.sh:47, 50` *(blinded cited L56, 60)* | Passes `-lm` to both `gcc` builds even though `src/popper_falsifier.c` never includes `<math.h>` and contains zero floating-point types/calls. Independently verified that both `-O2` and `-fsanitize=address,undefined` compile cleanly with `0` warnings and replay all `1,585` witnesses without `-lm`. | Drop `-lm` from `check.sh:47, 50` to match `src/popper_falsifier.c:7-9` and `run_popper_machine.py:53, 58`. |
| **N4** | **NIT** | Independent source audit | `studies/popper-machine/nebius_batch_adapter.py:166, 171, 384-398` | (a) `--dry-run` skips `HARD_MAX_BUDGET_CENTS` validation (`--max-budget-cents 9999` exited `rc=0` printing `"requested_cap_cents": 9999`) and estimates tokens via `len(prompt) // 3` instead of `len(prompt) // 3 + 128` (`L190`); (b) `1 <= max_budget_cents <= HARD_MAX_BUDGET_CENTS` accepts `bool`/`float` (not strictly `int` excluding `bool`); (c) `NEBIUS_API_BASE` does not validate `http://`/`https://` scheme before `urllib.request.urlopen`. Live requests remain hard-capped at `800` cents by `NebiusBatchClient.__init__`. | Enforce `isinstance(max_budget_cents, int) and not isinstance(max_budget_cents, bool)` and cap check in `--dry-run`; restrict `api_base` scheme to `http`/`https`. |
| **N5** | **NIT** | Independent runtime audit | `studies/popper-machine/test_popper_mutations.py:308, 324` | `shutil.copytree(_HERE / "results", rdir)` preserves source file modes; running `test_popper_mutations.py` directly inside a `chmod -R a-w` snapshot fails at M18 (`rp.write_text(...)`) with `PermissionError` (directly reproduced). Passes cleanly (`20/20`) on standard writable checkouts and CI. | `chmod` copied temp files writable after `shutil.copytree` in M18/M19. |
| **N6** | **NIT** | Independent source audit | `studies/popper-machine/popper_falsifier.py:1232-1233, 2081-2085, 2457-2459` | `WitnessBank.triage_raw` and `triage_env` (`targ[:160]`) are populated in `build_witness_banks` but never referenced in `adjudicate_conjecture`, which iterates `bank.stress_env` directly. Harmless dead fields. | Remove unused `triage_raw`/`triage_env` fields or wire Phase-1 triage explicitly. |

---

## 3. Verification Matrix — Exact Cross-Checks

### 3.1 Zero-Float AST/DSL & Dual-Engine Integrity
- **Python AST scan (all 5 `.py` files):** `0` bare `assert`s, `0` `eval()`/`exec()`/`__import__()` calls. `popper_falsifier.py` and `test_popper_mutations.py` have **`0` float literals and `0` `float()` calls**; `math` is used strictly for integer operations (`isqrt`, `gcd`, `comb`). `compile` in `run_popper_machine.py:123` is `re.compile(...)`; `float()` in `nebius_batch_adapter.py:131` and `run_popper_machine.py:588, 705` touches confidence metadata / display rounding only, never mathematical adjudication.
- **C11 source audit (`src/popper_falsifier.c`, `2,269` lines):** `0` `#include <math.h>`, `0` `float`/`double` declarations or operations (timing uses integer `struct timespec` arithmetic at `L2250`). Checked `Rat` ops guard `INT128_MIN`, zero denominators (`EVAL_DIVZERO`), and `__int128` overflow (`EVAL_OVERFLOW -> OVERFLOW_ESCALATE`), with an exact continued-fraction fallback in `rat_cmp` (`L207-235`, mathematically verified for positive/negative and terminating fractions). Parser precedence (`add -> mul -> unary -> pow`, exponent `0..6`, float literals rejected at `L530-533`) matches Python across all 14 domains.

### 3.2 Independent Count & Consistency Cross-Checks
- **Partition integrity:** `2,928` corpus rows (`2,928` unique IDs; `2,927` unique `(domain, lhs, op, rhs)` tuples due to `external_llm_b_022 == trap_019`) = **`1,585` falsified + `1,343` survived** (`0` overlap, `0` missing, `0` extra). `0` duplicate JSON keys across all 5 JSON/JSONL files; `0` symlinks; `0` CRLF files.
- **By family (all exact):** `A_spectral_schur` `804 = 430 + 374` (`101` Pareto); `B_fwht_quant` `864 = 462 + 402` (`137` Pareto); `C_number_theory` `654 = 401 + 253` (`70` Pareto); `D_f2_coding` `606 = 292 + 314` (`74` Pareto). Total Pareto-sharp brackets: `101 + 137 + 70 + 74 = 382`.
- **By source & traps:** `external_llm_a` `125` (`36` killed, `89` survived), `external_llm_b` `84` (`17` killed, `67` survived), combined external **`53 / 209` (`25.36%`)**, high-confidence (`>= 0.80`) **`27 / 161` (`16.77%`)**, `grammar_symbolic` `2,669` (`1,482` killed), `planted_false_trap` **`50 / 50` (`100.0%`)** killed.
- **Honest novelty & epistemic boundary:** All **`1,343 / 1,343`** entries in `results/survivors_queue.json` carry `verification_status == "EMPIRICAL_SURVIVOR_UNPROVED"` and contain `sorry` in `lean4_36_obligation` (`937` tagged `N0`, `406` tagged `N1`). Every worked counterexample (`a_085`, `a_077`, `a_022`, `a_099`, `a_054`, `a_060`, `trap_045`) and all 8 Pareto bracket pairs (`sym_2130/2131`, `sym_2149/2150`, `sym_2052/2053`, `sym_2069/2070`, `sym_1601/1602`, `sym_1970/1971`, `sym_2327/2328`, `sym_1330/1331`, `sym_1387/1388`) verified cell-for-cell against `falsification_witnesses.jsonl` and `survivors_queue.json`.

### 3.3 Offline 3-Mode Python Parity, Dual C11 Replay, Mutations & Corpus Reproducibility
Executed cleanly offline (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) against an isolated temp copy with disk-backed `TMPDIR`:

| Target | `-I -B` | `-I -O -B` | `-I -B -W error` | 3-Mode Byte Parity & Output Digest |
|---|---|---|---|---|
| `popper_falsifier.py` | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | **IDENTICAL** (`58 B`, `sha256:42be1960...`, `targeted=8671, random=3400`) |
| `nebius_batch_adapter.py --selftest` | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | **IDENTICAL** (`73 B`, `sha256:2f021714...`, `4/4 checks passed, hard_cap_cents=800`) |
| `run_popper_machine.py --verify-only` | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | **IDENTICAL** (`168 B`, `sha256:afe0a8f9...`, `survivors=1343`, `witnesses_py_c11_o2_asan=1585`) |
| `test_popper_mutations.py` (`20` mutants) | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | `rc=0`, `0 B` stderr | **IDENTICAL** (`1,494 B`, `sha256:f012ae21...`, **`20/20 KILLED`**) |

- **Standalone C11 `-O2 -Wall -Wextra -Werror` (without `-lm`):** `rc=0`, `0 B` stderr (`1.006 s`), `--verify-witnesses` -> `C11_WITNESS_REPLAY_OK verified=1585` (`0.013 s`, `sha256:d1b3cd48...`).
- **Standalone C11 `-O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined` (without `-lm`):** `rc=0`, `0 B` stderr (`2.301 s`), `--verify-witnesses` -> `C11_WITNESS_REPLAY_OK verified=1585` (`0.057 s`, `0` ASan/UBSan alerts).
- **Corpus reproducibility:** `generate_conjectures.py` regenerated `corpus/conjectures_corpus.jsonl` **byte-for-byte identically** (`sha256:86b52a27bfd35d425be1a988ef92a942ee371cb321491ebc1e81349118ecf5cb`, `2,928` lines, `0.112 s`).
- **Checksums & bytecode:** `sha256sum -c SHA256SUMS` **`13 / 13 OK`**, `pycache_count=0`, `pyc_count=0`.

### 3.4 Public-Repo Hygiene Scan (`16 / 16` Files)
- Secrets / API keys / private keys: **`0` hits**
- Personal paths (`/home/<user>`, `/Users/<user>`, `C:\Users\...`): **`0` hits**
- Internal IDs (`EXP-Q*`, `LPI-*`, `SOP-*`, `VIBE-*`, `Track S*`, `CS-*`, `KG-*`, `AUDIT-*`, `#45xx`): **`0` hits**
- AI vendor / model / CLI names (`openai`, `anthropic`, `claude`, `gpt-*`, `gemini`, `mistral`, `qwen`, `deepseek`, `llama`, etc.): **`0` hits** (`external_llm_a`/`external_llm_b` anonymisation clean throughout)

---

## 4. Staged File Manifest (`16 / 16` Verified & Blinded-Covered)

| # | Path | Lines | Bytes | Git Blob SHA-1 | SHA-256 (prefix) | Blinded `read_file` Calls |
|---:|---|---:|---:|---|---|---:|
| 1 | `.github/workflows/popper-machine.yml` | 34 | 723 | `8de7f4054489b09ee9516b7bf5007a6ae143e90a` | `85040915d8e5` | 1 |
| 2 | `studies/popper-machine/README.md` | 94 | 11,527 | `1af27a74052a3c71db6c1d2e82610437c67f38a9` | `269f108a996e` | 1 |
| 3 | `studies/popper-machine/SHA256SUMS` | 13 | 1,178 | `7e46cade57a86f12fd2c7047b309520e5940ca07` | `76b68c14f3f7` | 1 |
| 4 | `studies/popper-machine/check.sh` | 64 | 2,514 | `f05d5fafcc4e7b94f709f2c186baa4ad35a51142` | `620d8c63f238` | 1 |
| 5 | `studies/popper-machine/corpus/conjectures_corpus.jsonl` | 2,928 | 737,014 | `cb66a570ce0de6eb64ac2600720727e428a33455` | `86b52a27bfd3` | 3 |
| 6 | `studies/popper-machine/corpus/external_llm_conjectures.json` | 2,510 | 65,445 | `0cbd618373450d17538cd8b759842ae45e72806e` | `ea6788435044` | 3 |
| 7 | `studies/popper-machine/generate_conjectures.py` | 764 | 61,231 | `5842602f81436de54655dce01e909cd86462a979` | `1258a33245bc` | 2 |
| 8 | `studies/popper-machine/nebius_batch_adapter.py` | 404 | 16,207 | `48ad4c613aff2116eecf63a00a6977b59d1deda0` | `6c5bed46172f` | 1 |
| 9 | `studies/popper-machine/popper_falsifier.py` | 2,591 | 96,808 | `c88fce002addf9aa73cd71edde985cbedc56b205` | `04fffdb51293` | 5 |
| 10 | `studies/popper-machine/results/falsification_witnesses.jsonl` | 1,585 | 546,523 | `e5b3da59609d0f3d570a7163c795af17b5ea54f8` | `20b8441c1613` | 3 |
| 11 | `studies/popper-machine/results/popper_report.json` | 578 | 15,103 | `325400f49b3fe92c8392695dd8245e4f6ad4c192` | `a62f802beef4` | 1 |
| 12 | `studies/popper-machine/results/survivors_queue.json` | 33,129 | 1,319,023 | `d6004e22459614921eacd06d787d5e4371c01f47` | `144d7ccb777c` | 3 |
| 13 | `studies/popper-machine/run_popper_machine.py` | 864 | 39,343 | `28d5fcdea3bb16cca38032b4c1b398ee35c0d856` | `953448a1ca50` | 2 |
| 14 | `studies/popper-machine/src/popper_falsifier.c` | 2,269 | 77,052 | `13812add9f53b6d02a14f6ee11220298d446cd5f` | `207af555c671` | 5 |
| 15 | `studies/popper-machine/test_popper_mutations.py` | 359 | 16,470 | `d7eccf0191a41d6aee8ff1119112650f08625289` | `33ef4692e458` | 1 |
| 16 | `PR_90_BODY.md` *(fetched)* | 15 | 3,482 | `f5db64cb89c550fe8d8c3df8ec78f40c1883e0d4` | `2d8df4fbb21e` | 1 |

---

## 5. Cleanup Confirmation

- `chmod -R u+w "$HOME/.cache/aletheia-snaps/f0_pr90_audit" && rm -rf "$HOME/.cache/aletheia-snaps/f0_pr90_audit" && rmdir "$HOME/.cache/aletheia-snaps" 2>/dev/null || true`
- Verified: **`SNAPSHOT_REMOVED_OK`**, **`PARENT_DIR_REMOVED_OK`**, local target checkout **`LOCAL_REPO_DIRTY_LINES=0`**, **`0` `__pycache__`**, **`0` `*.pyc`**.
