# `Moissanite-Labs/sili-vertical` — Public-Release Sanitization & R1 Closure Receipt (`2026-12-05`)

## Summary

- **Repository:** `Moissanite-Labs/sili-vertical` (local checkout `$HOME/Projects/expedition/repos/sili-vertical`)
- **Live Remote Visibility:** **`isPrivate: true`** (UNCHANGED — held private pending R2 blinded pre-flip delta audit PASS)
- **Prepared Clean Orphan Branch (Local Only, R1-Closed Rebuild):** `release/public-clean` @ **`6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`** (`1` root commit, `0` parent commits, `24` files, `0` leaks in full history; supersedes R1 snapshot `83dcb551718d3b688d6ef1f8558ef195d3477a19`)
- **Preserved Original Branches (Untouched Locally & Remotely):**
  - `main`: `d092a47bb4f4dd3ab76f980815afc452d8e2fa96`
  - `feat/track2b-v5-adapters`: `7471182ffb2bc024ed3f28508b47710bf6b2a519`
- **External Full-History Backup Bundle:** `$HOME/Projects/expedition/scratch/sili_vertical_prepub_backup.bundle`
  - SHA-256: `ccffaa875838cba53a863b6aebf441da58ff2c4165d9d85e9b74e07a136d9b76`
  - `git bundle verify`: **OK** (`6` refs, `160` objects, complete history of both `main` and `feat/track2b-v5-adapters`)
- **Staged Issue `#1` & Repo Description Replacement:** `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` (sanitized, zero scaffolding/internal IDs, exact `k_fwht64`/`k_gl128` `8.00 GiB` / `8.59 GB` math)
- **Sibling Isolation:** Zero edits to `$HOME/Projects/expedition/scratch/track2b_v2/` or `$HOME/Projects/expedition/scratch/eka1_adapter/`. Zero local GPU runs or weight downloads (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`).

---

## 1. R1 Audit Closure Table (`AUDIT_SILI_VERTICAL_PUB_DEC05.md` -> `release/public-clean @ 6cc10d20`)

| Finding | Severity | Location | Closure Applied (`6cc10d20`) | Verification Evidence |
| :--- | :--- | :--- | :--- | :--- |
| **`P1-1`** | `P1` | `LICENSE` | Replaced 17-line boilerplate snippet with canonical verbatim full Apache License 2.0 text (`201` lines, `11,358 B`, LF-only, preserving `Copyright 2026 Moissanite-Labs Contributors` in the appendix notice). | `LICENSE` line count `201`, `CRLF=0`, `audit-check PASS`. |
| **`P1-2`** | `P1` | `src/sili_vertical/v5_hf_packer.py:615-626`; `tests/test_sili_vertical.py:3099` | Removed all `PRE-AUDIT` / `TEAM-OPEN` literals from `_RX_DRAFT_MARKER` and test fixtures (replaced with generic `DO-NOT-PUBLISH` / `INTERNAL-ONLY` / `DRAFT-ONLY` / `UNPUBLISHED-DRAFT`) and replaced the scan-evasion comment with a plain descriptive comment. | `git log release/public-clean -p` scan `0` hits for `PRE-AUDIT`/`TEAM-OPEN`/`avoid self-match`; `scan_dir_release_hygiene` `PASS` (`24/24`); `v5_neg` `84/84 PASS`. |
| **`P1-3`** | `P1` | `README.md:91, 145`; `src/sili_vertical/v5_hf_packer.py:825, 4321-4360` | Removed all `"verbatim"` upstream-licence claims across `README.md` and `v5_hf_packer.py` (`OpenMDW-1.1` note); aligned prose honestly with emitted explicit licence identifier, `NOTICE_UPSTREAM_LICENSE.txt`, and canonical pinned `LICENSE` URL; updated `run_live_pack` to parse and validate the actual written `README.md` frontmatter and `NOTICE_UPSTREAM_LICENSE.txt` via `validate_license_inheritance(...)`. | `git log -p` `0` verbatim-licence overclaims; `v5_hf_packer` unit & mock pack tests `PASS`. |
| **`P1-4`** | `P1` | `scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md` | Stripped all operator scaffolding lines (former `:3` `blinded pre-flip` / `release/public-clean` banner and `:36` `IC_kwDOWHniy88AAAABuyedcQ` / `#7434902897`), reconciled exact `k_fwht64` (`>= 8.00 GiB` / `8.59 GB`, below `16.00 GiB` / `17.18 GB` host `sv_fits_warp_rows` cap) and `k_gl128` (`>= 8.00 GiB` / `8.59 GB`) overflow bounds without decimal/binary unit mixing, removed closed `nvfp4_pack_py` item, and refreshed SHA/digests in `apros` prose. | `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`; `0` internal IDs/scaffolding. |
| **`P1-5`** | `P1` | `src/sili_vertical/slqw4_native_runtime.py`; `tests/test_sili_vertical.py`; `README.md:80` | Added fail-closed `_checked_greedy_argmax`, `_checked_moe_router_topk`, and `_checked_block_topk` rejecting empty arrays, `NaN`, and `±Inf` across `Slqw4NativeRuntime.generate_greedy`, `_run_moe_layer`, `_run_qsa_layer`, and `reference_greedy_decode_slqw4_py` (`EMPTY_LOGITS` / `NONFINITE_LOGITS` / `EMPTY_ROUTER_LOGITS` / `NONFINITE_ROUTER_LOGITS` / `NONFINITE_ROUTER_PROBS` / `EMPTY_QSA_SCORES` / `NONFINITE_QSA_SCORES`), with `16` new deterministic unit & end-to-end negative controls. | `3x -I` venv `PASS` bit-exact (`manifest_neg_controls`: `25` codes incl. all `16` new `argmax`/`softmax`/`topk` guards). |
| **`P2-1`** | `P2` | `src/sili_vertical/v5_hf_packer.py:26` | Updated docstring `"22-prefix"` -> `"30-prefix"` to match `_STRIP_PREFIXES` (`30` entries) and `README.md:91`. | Docstring/code parity verified (`30 == 30`). |
| **`P2-2`** | `P2` | `lean/CausalEndocrineGate.lean:1`; `lean/VerifyAxioms.lean:1` | Added `-- SPDX-License-Identifier: Apache-2.0` headers to both Lean files. | `lake build` `0` warnings, `17/17 []` axioms, `leanchecker --fresh RC=0`, `audit-check --lean-audit PASS`. |
| **`P2-4`** | `P2` | `README.md:91`; `SILI_VERTICAL_PUBLIC_ISSUE1.md` | Distinguished `--plan-hf-jobs` (purely local `$0.00` plan) from `--dry-run-all` (`$0.00` `11/11` validation through `hf jobs` CLI). | Both `--plan-hf-jobs` (`10` specs) and `--dry-run-all` (`11/11 PASS`) verified. |
| **`P2-5`** | `P2` | `src/sili_vertical/codecs_ref.py:530`; `tests/test_sili_vertical.py` | Added `len(vec) > 0` guard in `nvfp4_pack_py` matching C11 `sv_nvfp4_pack_cpu` (`n_vecs == 0 -> SV_ERR_INVALID_ARG`) + `NEG-32` parity test. | `core_neg_count = 32` across both venv and bare Python `3x -I`. |
| **`P2-6`** | `P2` | `README.md:9, 79`; `SILI_VERTICAL_PUBLIC_ISSUE1.md` | Clarified `26` `sm_86` kernels as `17` core `.slqw v4` inference/pack kernels + `1` thermal-soak utility kernel `k_soak_fma` + `8` universal `.slqw v5` adapter kernels `A1..A4`. | Matches `26/26` PTXAS entry functions in `csrc/quant_kernels.cu`. |
| **`P2-7`** | `P2` | `tests/test_sili_vertical.py` | Renamed internal round/priority test identifiers (`manifest_r5_*` -> `manifest_neg_*`, `_r6_*` -> `_s2_4m_*`, `r6t_*` -> `s2_4m_*`, `sv_r5_` -> `sv_neg_`, `cuda_r2_p*_*` -> `cuda_*`). | `git log -p` `0` hits for `manifest_r*` / `_r[1-6]_` / `r6t_` / `sv_r*` / `cuda_r2_p*`. |
| **`P2-9`** | `P2` | `README.md:91`; `src/sili_vertical/v5_hf_packer.py:20`; `SILI_VERTICAL_PUBLIC_ISSUE1.md` | Reconciled family wording to `"10 reference open-weight model specs spanning 9 family IDs across 8 model lineages"`. | Exact match with `len(PHASE1_FAMILIES) == 10` and `len(FAMILY_IDS) == 9`. |

*Deferred non-blocking items (`P2-3` `Makefile` hygiene target, `P2-8` `k_fwht64`/`k_gl128` `(size_t)` widening):* tracked cleanly in the Issue `#1` Non-Blocking Hardening Backlog with exact `8.00 GiB` / `8.59 GB` thresholds; zero risk to existing C/CUDA/SASS ABI.

---

## 2. Verification Gates on Rebuilt `release/public-clean` (`6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`)

All checks below executed on a fresh `git archive` export of `release/public-clean @ 6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` in an isolated temporary directory (cleaned up post-run; repo working tree untouched and clean):

| Gate | Command / Scope | Result | Exact Evidence / Hashes |
| :--- | :--- | :--- | :--- |
| **Git Orphan & Remote Visibility** | `git rev-parse`, `git rev-list --parents -n 1`, `git rev-list --count`, `gh repo view` | **PASS** | `release/public-clean = 6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` (`1` commit, `0` parents, `24` files); `main = d092a47b`, `feat/track2b-v5-adapters = 7471182f` untouched; `isPrivate: true` |
| **Full-History Leak & AST Scan** | `git log release/public-clean -p` (`1,297,346` chars) + AST `Assert` walk + relative link check | **PASS (`0/0`)** | `0` `PRE-AUDIT`/`TEAM-OPEN`/`avoid self-match`/internal IDs/board IDs/round tags/host paths/private `ahrazzle/*-v2`/secrets/verbatim-licence overclaims; `0` AST `Assert` (`10` `.py`); `0` broken MD links; `LICENSE = 201` lines |
| **Self Hygiene Gate** | `scan_dir_release_hygiene(export_dir)` | **PASS** | `files_scanned=24`, `leaks=0`, `draft_markers=0`, `prose_hygiene_clean=True` |
| **Tree Hygiene** | Full recursive walk (`followlinks=False`) | **PASS** | `TOTAL_FILES=24`, `ELF=0`, `WEIGHTS=0`, `PYCACHE=0`, `CRLF=0`, `SYMLINKS=0`, `BROKEN_MD_LINKS=0` |
| **`aletheia audit-check`** | `--safety-scan --include-host-hygiene` on clean `24`-file export + `--lean-audit --allow-project-import CausalEndocrineGate` on `lean/` + `--strict-ancestors` on `ISSUE1.md` & receipt | **PASS** | `RC=0` across export (`24/24`), `lean/` (`2/2` `.lean` files, `0` findings), `SILI_VERTICAL_PUBLIC_ISSUE1.md`, and `SILI_VERTICAL_PUB_PREP_RECEIPT.md` |
| **Lean `4.36.0` Pure-`Init`** | `lake build` + `lake env lean VerifyAxioms.lean` + `lake env leanchecker --fresh` | **PASS** | `lake build RC=0` (`0` warnings), **`17/17 []`** literal `does not depend on any axioms`, `leanchecker --fresh CausalEndocrineGate RC=0`, `leanchecker --fresh VerifyAxioms RC=0` |
| **C11 ASan + UBSan** | `make test-cpu` (`-fno-sanitize-recover=all`) | **PASS** | `RC=0`, `stdout=469 B`, `stderr=0 B` |
| **CUDA `sm_86` PTXAS & SASS** | `make lib` + `make sass-audit` + `make NVCC= sass-audit` | **PASS** | **`26/26` kernels** `10..48` regs (`<= 48`), `0 B` stack, `0 B` spill, **`LDL=0 / STL=0`**; empty `NVCC` fails closed (`RC=2`) |
| **Python `3x -I` (CPU Venv)** | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **PASS (`3/3` bit-exact)** | `RC=0`, `5,257 B`, `stderr=0 B`, `stdout sha256: 8920cfd6c43d390a524e2fc330601d0d50f9dc5aac5142f2be81624c2f60f717`, `payload sha256: 3a606444d639be8b02257904f6074092516fd1ed6806eeef763c193f2d882230` (`32` core + `84` v5 + `25` manifest/runtime neg controls) |
| **Python `3x -I` (Bare Python)** | `/usr/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **PASS (`3/3` bit-exact)** | `RC=0`, `4,020 B`, `stderr=0 B`, `stdout sha256: a547e0a39f9269e2f98384dbdef5524295d15d77b953ba6c0b834d43fc334e82`, `payload sha256: 596e896a2914b05aa4ab71cad044c70b03036a3f0b6851fd6a5aa17cf99f7121` (`32` core + `84` v5 neg controls; torch suite cleanly skipped) |
| **Bench & Packer Dry-Run** | `bench_cold_warm_laptop.py --mode cpu`, `v5_hf_packer --plan-hf-jobs`, and `--dry-run-all --namespace M-Labs` | **PASS** | Bench `RC=0` (`1,604 B`, `stderr=0 B`, `sha256: 5a3e0cd5...`); `--plan-hf-jobs` `10` specs; `--dry-run-all` `11/11 PASS` (`$0.00`, `total_usd_exact="3961/100"`, `budget_cap_usd="3961/100"`) |

*Scope note:* All local verification gates ran offline on CPU (`CUDA_VISIBLE_DEVICES=""`) plus `nvcc` `sm_86` PTXAS/SASS compilation and audit; live `sm_86` GPU runtime execution was not invoked (`WEIGHTS=0`).

---

## 3. `apros` Checklist (`README.md`, Repo Description, Issue `#1`)

- [x] Loaded global `$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md` prior to revising `README.md` and `SILI_VERTICAL_PUBLIC_ISSUE1.md`.
- [x] Composed technical research register: British/international prose spelling (`Quantised`, `quantisation`, `dequantisation`, `artefacts`, `formalisation`, `Licence`) while preserving exact code identifiers, zero generic hype, zero signpost narration.
- [x] Honest implementation alignment: `README.md` matches emitted `NOTICE_UPSTREAM_LICENSE.txt` / licence metadata / canonical URL (no `"verbatim"` overclaim), distinguishes `--plan-hf-jobs` vs `--dry-run-all`, clarifies `17 + 1 + 8 = 26` kernels and `10` specs / `9` family IDs / `8` model lineages, and reports exact `k_fwht64` / `k_gl128` `8.00 GiB` (`8.59 GB`) overflow bounds.
- [x] Zero internal IDs, zero audit-round/severity tags, zero private HF repo URLs, zero operator scaffolding in `SILI_VERTICAL_PUBLIC_ISSUE1.md`, zero broken relative links (`0/0`).

---

## 4. Exact Post-R2-Audit Flip Sequence (DO NOT Run Until Blinded R2 Delta Audit Certifies `PASS`)

1. Blinded R2 delta audit inspects `$HOME/Projects/expedition/repos/sili-vertical` on `release/public-clean @ 6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d` plus `$HOME/Projects/expedition/scratch/SILI_VERTICAL_PUBLIC_ISSUE1.md`.
2. After R2 `PASS (0 P0 | 0 P1)`:
   - Force-push `release/public-clean:refs/heads/main` and delete remote `feat/track2b-v5-adapters` (`git push origin --delete feat/track2b-v5-adapters`) so zero internal history or branch names exist on origin.
   - Update GitHub repo description and Issue `#1` title, body, and existing comment (`IC_kwDOWHniy88AAAABuyedcQ`) from the clean sections of `SILI_VERTICAL_PUBLIC_ISSUE1.md`.
   - Flip visibility `gh repo edit Moissanite-Labs/sili-vertical --visibility public --accept-visibility-change-consequences`.
   - Verify `gh api repos/Moissanite-Labs/sili-vertical/code-scanning/default-setup --jq .state` post-flip (`not-configured` or disable if duplicate `codeql.yml` is later added).
