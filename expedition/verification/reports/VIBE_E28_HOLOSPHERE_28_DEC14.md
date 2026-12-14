# Blinded Adversarial RO Audit Report — `Moissanite-Labs/holosphere#28` (`VIBE-E28`)

- **Target PR:** [`Moissanite-Labs/holosphere#28`](https://github.com/Moissanite-Labs/holosphere/pull/28) (`feat/caelis-v2-compounding` -> `main@c8b3713b3696699000bc15d570ea7ef0a7361cd2`, strictly add-only `14` files: `.github/workflows/verify-caelis-v2-compounding.yml` + `13` files under `studies/caelis-v2-compounding/`)
- **Audited PR Commit:** `ab6652d97cc7b23f810341232c76c41205a70ac9` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `14` added files, `+7,160/-0`, strictly add-only, `WEIGHTS=0`; all `14/14` exported files git-blob-SHA verified against GitHub PR files API)
- **Companion Live HF Model:** [`ahrazzle/caelis-v2`](https://huggingface.co/ahrazzle/caelis-v2) at commit `05d61f8d4857f91048f1187c0d4fca14e84ad870` (`HTTP 200`, `private=false`, `gated=false`, `disabled=false`, `13` files, `base_model=["ahrazzle/caelis-v1"]`; membership verified at position `9` of `10` in [`ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`](https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768); parent [`ahrazzle/caelis-v1`](https://huggingface.co/ahrazzle/caelis-v1) verified live at `88efa4facc68c3401d5384920265330a03f58f19`, `private=false`, `model.safetensors` `771,604 B`, LFS SHA-256 `21c18a41948060ecd0e7fe5614118c9e7aaf28ec3a1f0c3f3fa97da1cb908169`)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls, 100% blinded `6,555 B` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `84.9s` [`03:20:22.238Z`–`03:21:47.144Z`], `steps=9`, `671,631` input / `546,816` cached / `7,813` output tokens, `cost_usd=0.0`, `48` `file_system.read_file` calls reading all `19/19` snapshot files end-to-end)
- **Snapshot Lifecycle:** Exported exact `ab6652d97cc7b23f810341232c76c41205a70ac9` PR tree (`14/14`) + `PR_28_BODY.md` + `hf_live/{README.md,config.json,SHA256SUMS,NOTICE_UPSTREAM_LICENSE.txt}` (`19` files / `324,246 B` total; no `model.safetensors` downloaded) into `$HOME/.cache/aletheia-snaps/hs28_audit/` (`chmod -R a-w`); post-verdict unlocked (`chmod -R u+w`), purged (`rm -rf`), and empty parent `$HOME/.cache/aletheia-snaps/` removed via `rmdir` (verified absent).
- **Live GitHub CI (`gh pr checks 28 --repo Moissanite-Labs/holosphere`):** **19/19 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — including all `3` Python versions (`3.11`, `3.12`, `3.13`) of `Verify Caelis-v2 Ancestry Compounding Study`, `CodeQL` (`actions`, `c-cpp`, check), `HoloSphere CPU & Lean 4`, `Verify HoloSphere-V4`, `Verify SiliSphere`, and `Verify SiliSphere-2.0`.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`5` minors** [`4` blinded + `1` mech], **`3` info**; PR `#28` is merge-safe; recommend applying `M1`–`M3` doc clarifications on live HF `README.md` and `STUDY.md`, `M4` rounding alignment, and `M5` follow-up upgrade of 5 inline exact-$\mathbb{Q}$ mutant closures).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `4` minors, `2` info; all `19/19` snapshot files inspected via `48` `file_system.read_file` calls, `0` bash/write calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU & Live APIs)

Executed on an isolated temporary writable copy prior to `chmod -R a-w` (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `<200 MiB` RAM; temporary copy removed via `EXIT` trap):

- **Digest & Cross-Repo Byte-Identity Verification:**
  - PR `#28` `studies/caelis-v2-compounding/SHA256SUMS`: `sha256sum -c SHA256SUMS` -> `RC=0`, **`12/12` OK**.
  - Live HF `ahrazzle/caelis-v2@05d61f8d4857` `SHA256SUMS`: **`10/10` OK** (`9` text/JSON files verified by downloaded SHA-256 + `model.safetensors` verified without download via HF Tree API LFS `oid` = `486c2ef6aa620b5d5a03dba9c717752b7955257c6d6fc350a90d0efb777c6ac8`, `1,042,668 B`).
  - `verification_receipt.json` `file_sha256`: **`11/11` OK** (outer-seals all `10` HF `SHA256SUMS` targets plus `SHA256SUMS` itself = `9cd4dda5...501c`, acyclic chain).
  - All `6` shared code/receipt files (`caelis_interpose.py`, `configuration_caelis_v2.py`, `eval_report.json`, `modeling_caelis_v2.py`, `nvml_telemetry.json`, `verification_receipt.json`) are **100% byte-identical** between PR `#28` and live HF `ahrazzle/caelis-v2`.
  - `model.safetensors` JSON header check (`Range: bytes=0-16383`, no weight download): `148` tensors, `257,251` total elements = `241,891` learned parameters (`174,999` frozen `v1` + `66,892` new `v2`) + `15,360` fixed Hadamard buffers (`3 × 64² + 3 × 32²`), exact match to `CaelisV2Model(CaelisV2Config.from_json_file(...)).state_dict()`. The HF Hub API's `safetensors.total = 257,226` equals `257,251 - 25` because Hub's parser omits `25` 0-D scalar tensors (`shape: []`).
- **3-Mode R4 Isolated Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `exact_q_oracle.py`: `RC=0`, `0 B` stderr, **byte-identical stdout** across all 3 modes (`sha256=3e361c333bc39537b9b916660cf9f1626813c782a0c16673c2eda5a9f80ff21e`), all `4/4` exact-$\mathbb{Q}$ families `passed: true`.
  - `test_caelis_v2_r4.py`: `RC=0`, `0 B` stderr, **byte-identical stdout** across all 3 modes (`sha256=ea99487091adf2b20a2e5807e27ec9036e52f4ed39dd1961d815f63a9ff8d4c5`); `r4_zero_bare_asserts: true`, `exact_q_all_passed: true`, `mutation_suite: 36/36 (1.0)`, `arch_mutants: 12/12 (survivors=[])`, `SO(4)` max logit diff `5.07e-7`, `SO(8)` `5.36e-7`, `mirror_diff = 0.013316`, `reload_delta = 0.0`, offline Schmitt-Cayley chatter reduction `6.116x`.
- **AST, Weights & Release Hygiene (`19/19` Snapshot Files):**
  - `0` `ast.Assert` across all `7` Python files (`5,017 L` total).
  - `WEIGHTS=0` in PR `#28` (`0` `.safetensors`/`.pt`/`.bin`/`.gguf`/ELF/`.pyc`), `0` CRLF/NUL bytes.
  - `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `VIBE-*`, `#45xx`/`#7xxx`), `0` host paths (`/home/`, `/Users/`, `/mnt/`, `/root/`, username), `0` secrets/`WC_PRIV`/`HOLD_PRIVATE_TOS`, `0` AI-vendor/model/CLI/swarm names, `0` `TODO`/`FIXME`/`XXX`/`HACK` across BOTH PR `#28` and live HF `README.md`.
- **NVML Telemetry & Verbatim Disclaimer Check:**
  - `nvml_telemetry.json` logs `6` real `NVIDIA L4` `~50 Hz` workloads (`160–161` samples, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `throttle_mask = 4`, `PROVISIONAL_CLOUD_GPU_NVML`) with exact verbatim disclaimer; `hf_live/README.md:155,207` reproduces the verbatim disclaimer + explicit `PUE` exclusion, and `STUDY.md:133-135` reproduces the verbatim disclaimer + `PROVISIONAL_CLOUD_GPU_NVML` / `throttle_mask = 4` disclosure.

---

## 3. Pillar-by-Pillar Audit & Findings

### Pillar (a): Exact Numerical & Structural Parity Across Live HF `README.md`, `STUDY.md`, `PR_28_BODY.md`, and Sealed Receipts — **PASS_WITH_NITS**

- **Quantitative Parity:** Every numerical result in `PR_28_BODY.md`, `STUDY.md`, and `hf_live/README.md` reconciles exactly with `eval_report.json`, `nvml_telemetry.json`, and `verification_receipt.json`:
  - Ancestry: `109/109` frozen `v1` tensors (`174,999` params, `0.000000` drift) + `66,892` `v2` params (`39` new keys) = `241,891` params (`148` keys, `1,042,668 B`).
  - Inherited `E1–E3` & All-4: `E1 0.9750` (`312/320`), `E2 1.0000` (`320/320`), `E3 0.9969` (`319/320`), `E1–E3` mean `0.990625` (`+0.00 pp`, `std = 0.0000`), All-4 mean `0.992969` vs `v1` `0.805469` (`+18.75 pp`).
  - `E5` 6-arm (`n = 640` OOD, 3 seeds): `caelis-v2` `1.0000 ± 0.0000` (`640/640`, $0.25^{640} \approx 1.48 \times 10^{-386}$; axes $0.5^{640} = 2.19 \times 10^{-193}$), `EuclideanTransformerBaseline` `0.2526 ± 0.0273`, `TwoBodyGramBaseline` `0.2531 ± 0.0044`, `v1` zero-shot `0.2500` / fine-tuned `0.4823 ± 0.0078`, no-chiral `0.5005 ± 0.0128`, shuffled-label null `0.2979 ± 0.0656`.
  - `E4` nulls & invariance: 24-perm $S_4$ mean `0.250000` across `E1/E2/E3/E5`, 16-seed feature-scrambled nulls in `[0.2434, 0.2537]`, `SO(4)` logit diff `1.43e-6`, `SO(8)` `9.54e-7`.
  - Near-singular stability (`200` clouds): `0.0%` FL failure, max residuals `0.0` / `4.44e-16` / `2.00e-15` / `2.78e-15`, `100%` finite outputs vs `100%/100%/100%/98%` raw Cholesky failures.
  - Large-$N$ GPU scaling (`NVIDIA L4`): `N = 512` `v2_rel` `4.42x` speed (`79.67` vs `352.42 ms`) & `3.62x` VRAM (`1,104.23` vs `3,999.93 MB`); `v2_lin` `56.02x` speed (`6.29 ms`) & `119.46x` VRAM (`33.48 MB`; exact `3999.9272 / 33.4829 = 119.4618`). Only `N = 16` `v2_lin` speedup has a `0.01x` rounding mismatch in `STUDY.md:114` (`1.48x` vs exact `1.48524 -> 1.49x` in `hf_live/README.md:128`, **M4**).
  - Schmitt-Cayley (`16 -> 1`, dwell `3`, `13.35 -> 2.23` = `5.99x`, norm error `2.66e-15`) and cold reload (`delta = 0.000000`) match `eval_report.json` verbatim, with threshold-label mismatch noted under **M3**.
- **Doc-vs-Code Description Mismatch on Live HF Card:** `hf_live/README.md:82` mislabels `E3` as `"Directed 3-cycle / transitive closure (OOD)"` instead of the implemented 6-vertex signed-graph balance task (**M1**).

### Pillar (b): Mathematical Validity, Code-vs-Prose Fidelity & Honest Scope — **PASS_WITH_NITS**

- Zero-Cholesky Faddeev–LeVerrier recursion (`B_0 = I`, `e_p = tr(S B_{p-1})/p`, `B_p = e_p I - S B_{p-1}`), PSD clamping, `denom >= 1`, $O(N d^2)$ pushforward identities, $SU(2)$ rational Cayley unit-norm map, and `E5` 24-cell exact-$\mathbb{Q}$ witness (`tr(G^2) = 39/2`, `tr(G^3) = 53`, `T_ppp` `49/2` vs `101/4`, triangles `(2,0)` vs `(3,1)`, non-vanishing chiral det flipping sign under mirror) are mathematically sound and verified in exact `Fraction` arithmetic.
- `_chiral_signed_volume_4d` (`modeling_caelis_v2.py:130-172`) preserves exact $SO(4)$ invariance, flips sign under reflection, and returns zeros for `dim != 4` so $SO(8)$ invariance is never broken; `v2_gate` reads strictly parity-even `node_features[..., :10]`; checkpoint selection in `run_hf_job_caelis_v2.py` uses strictly in-distribution validation (`val_id_mean + 0.25 * val_id_min`, zero OOD peeking).
- Scope/limitations sections are honest about synthetic benchmarks, small-$N$ relational overhead, and provisional cloud NVML telemetry; however, `hf_live/README.md:205` inaccurately states that for $d > 4$ the chiral determinant is taken on the `"leading 4D coordinate slice"` whereas the code returns `0` (**M2**), and the schematic chiral frame formula in `hf_live/README.md:62` / `STUDY.md:27` simplifies the implemented barycentric power-weighted frame (**I1**).

### Pillar (c): Mutation-Test Genuineness (`36/36`), R4/CI Verification & Hygiene — **PASS_WITH_NITS**

- All `36/36` checks in `test_caelis_v2_r4.py` pass deterministically across all 3 `-I` modes (`0` bare `assert`s, `0` survivors), and `.github/workflows/verify-caelis-v2-compounding.yml` uses SHA-pinned actions (`checkout@v4.2.2`, `setup-python@v5.6.0`), least-privilege `permissions: contents: read`, `persist-credentials: false`, `timeout-minutes: 15`, `sha256sum -c`, 3-mode `-I` parity, and fail-closed hygiene checks.
- **Mechanical Audit Refinement (M5):** Inspecting `test_caelis_v2_r4.py` line-by-line shows it uses inline negative-test closures rather than AST source-level mutation of `exact_q_oracle.py`/`modeling_caelis_v2.py`. While `25` of the `36` checks exercise genuine operator/invariant or architectural failure paths (e.g., FL adjugate/sign/det perturbations, 24-cell vertex/mirror perturbations, `chiral_scale=0.0`, shear breaking $SO(4)$, weight/Hadamard corruption, ancestry shape mismatch), `5` exact-$\mathbb{Q}$ closures (`L200-221`, `L269-282`) check standalone arithmetic/loops (including constant tautologies like `Fraction(1, 7) == Fraction(1, 49)`) without calling `exact_q_oracle`, and `6` architectural mutants (`L442-471`, `L489-494`) are `ValueError` input-validation checks.

### Findings Table

| # | Severity | Source | Verified Location | Finding & Concrete Evidence | Suggested Fix |
| :---: | :---: | :---: | :--- | :--- | :--- |
| **M1** | **minor** | Blinded + Mech | `hf_live/README.md:82` | `E3` row describes task as `"Directed 3-cycle / transitive closure (OOD)"`, whereas `benchmarks_v2.py:99-124` (`signed_graph_classify_exact`), `prereg_caelis_v2.json:24`, and `STUDY.md:68` implement 6-vertex undirected signed-graph balance (`beta1` + cycle sign balance under $S_6$ + monotone warp). | Update live HF `README.md:82` to `"6-vertex signed-graph balance (OOD S_6 + monotone warp)"`. |
| **M2** | **minor** | Blinded + Mech | `hf_live/README.md:205` | Claims `"the SO(4) chiral determinant is computed on the leading 4D coordinate slice (d = 4 exact)"`; directly contradicted by `modeling_caelis_v2.py:140-145` (`if dim != 4: return zeros` to preserve exact $SO(d)$ invariance). | Update live HF `README.md:205` to state that `_chiral_signed_volume_4d` returns `0` for `d != 4` to preserve exact $SO(d)$ invariance. |
| **M3** | **minor** | Blinded + Mech | `STUDY.md:41,124`, `hf_live/README.md:68,136`, `PR_28_BODY.md:10` vs `caelis_interpose.py:207-208`, `exact_q_oracle.py:356-383` | Prose attributes `16 -> 1`, `dwell = 3`, and `5.99x` chatter reduction to model config thresholds `theta_low = 0.30, theta_high = 0.80`, whereas `run_schmitt_cayley_chatter_bench` and `exact_q_oracle.py` execute at `theta_low = 0.10, theta_high = 0.25` (`d_max = 1/16`, `ceil(0.15/0.0625) = 3`). | Distinguish model config defaults (`0.30 / 0.80`) from chatter-benchmark / oracle thresholds (`0.10 / 0.25`) in `STUDY.md` and `hf_live/README.md`. |
| **M4** | **minor** | Blinded + Mech | `STUDY.md:114` | `N = 16` `v2_lin` speedup printed as `1.48x` (from rounded `9.29 / 6.26`), whereas `eval_report.json` gives `1.4852389` (`hf_live/README.md:128` rounds to `1.49x`). | Print `1.49x` in `STUDY.md:114` (and optionally add explicit `PUE excluded` to `STUDY.md:135` to mirror `hf_live/README.md:155`). |
| **M5** | **minor** | Mech | `studies/caelis-v2-compounding/test_caelis_v2_r4.py:200-221,269-282,442-471` | `5` of `24` exact-$\mathbb{Q}$ mutant closures (`schmitt_*`, `weyl_*`) evaluate standalone arithmetic/tautologies (e.g., `Fraction(1, 7) == Fraction(1, 49)`) without invoking `exact_q_oracle` code under test; `6` of `12` arch mutants are `ValueError` validation checks. | Follow-up PR: convert those `5` closures into genuine source-level/AST or function-invoking mutations against `exact_q_oracle.py`. |
| **I1** | **info** | Blinded + Mech | `hf_live/README.md:62`, `STUDY.md:27` | Schematic chiral frame notation (`[u_i, Su_i, S^2 u_i, w_i]` / Gram powers) differs from the implemented barycentric power-weighted unit-moment frame `c_r = unit(mean(b^{r+1} u))` (`modeling_caelis_v2.py:136-172`); the claimed exact $\det(Q)$ pseudoscalar property holds identically. | Align formula with code or label as schematic. |
| **I2** | **info** | Mech | HF Hub API vs `model.safetensors` header | HF API reports `safetensors.total = 257,226`; `model.safetensors` header confirms `148` tensors = `241,891` params + `15,360` fixed Hadamard buffers (`257,251` total), minus `25` 0-D scalar tensors omitted by Hub's parser (`257,251 - 25 = 257,226`). | Informational; zero checkpoint discrepancy. |
| **I3** | **info** | Blinded + Mech | `hf_live/SHA256SUMS`, `verification_receipt.json`, PR `SHA256SUMS` | Clean acyclic sealing: HF `SHA256SUMS` (`10/10`, incl. `model.safetensors` LFS `oid`), `verification_receipt.json` (`11/11`, outer-sealing `SHA256SUMS`), PR `SHA256SUMS` (`12/12`, `WEIGHTS=0`). | None. |

*(Audit-harness note: the blinded reviewer cited `119.47x` once in prose for `N = 512` `v2_lin` VRAM reduction; exact `3999.927246 / 33.482910 = 119.4618`, confirming `STUDY.md` and `hf_live/README.md` `119.46x` are exact.)*

---

## 4. Blinded Reviewer Raw Verdict Excerpt (`vibe/mistral-large-4-0`)

> **VERDICT: PASS_WITH_NITS** — no BLOCKER or MAJOR findings; all cross-file numbers reconcile exactly, the math/oracle code matches the prose in substance, and the mutation/CI hygiene is genuine. Four MINOR doc-vs-code nits noted below.
>
> **Bottom Line:** PR #28 is merge-ready: every quantitative claim traces to a sealed receipt or exact-ℚ oracle, the mutation suite and CI gates are genuine and fail-closed, and hygiene is clean. The four MINOR nits are documentation-precision issues (one rounding, two description mismatches, one threshold labeling) that do not affect any result; the live HF `README.md` needs the E3-description and d>4 chiral-slice wording corrected before or alongside release, but nothing blocks merging the PR itself.
