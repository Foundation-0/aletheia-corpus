# Blinded Adversarial RO Audit Report — `Moissanite-Labs/siliquant#178` (`VIBE-E29`)

- **Target PR:** [`Moissanite-Labs/siliquant#178`](https://github.com/Moissanite-Labs/siliquant/pull/178) (`feat/hadamard-dc-separation-pcwsc` -> `main@065718fc48e6f0ecc0bd0b6cc5bf6a578a65fe69`, `21` changed files: `19` added [`.github/workflows/verify-hadamard-dc-separation.yml` + `18` files under `studies/hadamard-dc-separation-pcwsc/`] and `2` hub updates [`docs/data.json` `+5/-0`, `docs/hub.html` `+2/-2`], `8,690` additions / `2` deletions)
- **Audited PR Commit:** `4300e377e084c31dd42a11c80b004da2d708dc1b` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `WEIGHTS=0`, `WC_PRIV=0`; all `21/21` PR files git-blob-SHA verified bit-exact against GitHub PR files API)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls, 100% blinded `6,386 B` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `105.2s` [`04:12:39.946Z`–`04:14:25.139Z`], `steps=8`, `631,424` input / `475,136` cached / `9,475` output tokens, `cost_usd=0.0`, `60` `file_system.read_file` calls reading all `22/22` snapshot files end-to-end)
- **Snapshot Lifecycle:** Exported exact `4300e377e084c31dd42a11c80b004da2d708dc1b` PR tree (`19` added files + `PR_178_BODY.md` + `docs_patches/{data.json.patch,hub.html.delta.patch}`, `22` files / `385,454 B` total) into `$HOME/.cache/aletheia-snaps/sgha_dc_1_audit/` (`chmod -R a-w`); post-verdict unlocked (`chmod -R u+w`), purged (`rm -rf`), and empty parent `$HOME/.cache/aletheia-snaps/` removed via `rmdir` (verified absent). Zero edits to local `siliquant` checkout (`git status --porcelain` empty, `HEAD=4300e377e084c31dd42a11c80b004da2d708dc1b`).
- **Live GitHub CI (`gh pr checks 178 --repo Moissanite-Labs/siliquant`):** **12/12 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `Verify Hadamard DC Separation and Orthogonal PC-WSC+DRQ Study` (`33s`), `CI/cpu-parity-and-hygiene` (`3.11`/`3.12`/`3.13`), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `site hub check/hub-check` (`13s`), and `3` sibling study verifiers.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`4` minors** [`3` blinded + `1` mech], **`3` info**; PR `#178` is merge-safe as-is, with four minor doc/CI-enforcement polish items recommended for follow-up).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `3` minors, `3` info; all `22/22` snapshot files read end-to-end via `60` `file_system.read_file` calls, `0` bash/write calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU, `<250 MiB` RAM)

Executed on an isolated temporary writable copy (`mktemp -d` with `EXIT` trap, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `<250 MiB` RAM):

- **Git-Blob-SHA Parity (`21/21` PR Files):** Every file in `4300e377e084c31dd42a11c80b004da2d708dc1b` (`18` study files, `.github/workflows/verify-hadamard-dc-separation.yml`, `docs/data.json`, `docs/hub.html`) matched GitHub's PR files API `sha` bit-for-bit (`0` mismatches).
- **`SHA256SUMS` Integrity:** `sha256sum -c SHA256SUMS` returned **`17/17 OK`** (`0` failures).
- **5-Way Exact Parity (`exact_oracle.py` x3 `-I` modes == C11 `-O3` == C11 ASan/UBSan):**
  - `gcc -std=c11 -O3 -Wall -Wextra -Werror` (`hadamard_dc_pcwsc.c --exact-parity`): `1,109 B` stdout, `0 B` stderr, `SHA-256 = b2b52d08b2941ed9d0e2fe60056f84f52fb0c8c92dbcad3b6ee823b677b60fe4`.
  - `gcc -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -Wall -Wextra -Werror` (`--exact-parity`): byte-identical `1,109 B` stdout, `0 B` stderr, `SHA-256 = b2b52d08b2941ed9d0e2fe60056f84f52fb0c8c92dbcad3b6ee823b677b60fe4` (`0` ASan/UBSan findings).
  - `exact_oracle.py` across `-I -B`, `-I -O -B`, and `-I -B -W error`: byte-identical `1,109 B` stdout, `0/0/0 B` stderr, `SHA-256 = b2b52d08b2941ed9d0e2fe60056f84f52fb0c8c92dbcad3b6ee823b677b60fe4` (`FIVE_WAY_EXACT_PARITY=1`).
- **Deterministic Synthetic Benchmark Regeneration (C11 `-O3` & ASan/UBSan):**
  - Both `bin_o3 --bench-synthetic` and `bin_asan --bench-synthetic` reproduced committed `synthetic_results.json` (`61,445 B`, `0 B` stderr) bit-for-bit (`SHA-256 = 13ddefe0ac09f73ab16d438b6eac21a465e334eee7460e0d8579131bba7b3fc4`, `SYN_O3_EXACT_MATCH=1`, `SYN_ASAN_EXACT_MATCH=1`, zero UB or memory leaks across all 16 seeds).
- **3-Mode `-I` Mutation & Master CPU Verifier Parity:**
  - `test_mutations.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical `2,272 B` stdout, `0/0/0 B` stderr, `SHA-256 = 67fdf45dba821b271bfa3e7eb07bcbd9a01b74d70a9de026eb1298e68fb4ab4a`, **`26/26` (`100.0%`) killed**.
  - `verify_study_cpu.py --run-c11 --check-receipts` (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical `4,013 B` stdout, `0/0/0 B` stderr, `SHA-256 = 163bed4ca3afad030d07d92173e149eaac32f103208872fd3d582f3f31e05d39`, `"status": "PASS"`. Zero `__pycache__`/`.pyc` artifacts created.
- **Lean `4.36.0` Static Theorem & Axiom Audit (`HadamardDCSeparationCert.lean`, `VerifyAxioms.lean`, `axioms.log`):**
  - Exactly **`95`** public theorems (`0` private theorems), exact 1-to-1 match across `HadamardDCSeparationCert.lean` == `VerifyAxioms.lean` (`95` `#print axioms`) == `axioms.log` (`95` lines).
  - **`14`** axiom-free (`[]`), **`81`** using only constructive `[propext, Quot.sound]`, **`0`** `Classical.choice`, **`0`** `sorryAx`/`sorry`/`admit`, **`0`** `Lean.ofReduceBool`/`Lean.trustCompiler`, **`0`** custom `axiom`/`unsafe`/`implemented_by`/`extern`/`native_decide` declarations.
  - Zero external dependencies (`lake-manifest.json` `"packages": []`), pinned toolchain `leanprover/lean4:v4.36.0`.
- **Hygiene, Privacy & AST Scan (`21/21` PR Files + `PR_178_BODY.md`):**
  - `WEIGHTS=0` (`0` `.safetensors`/`.bin`/`.pt`/`.pth`/`.slqw`/`.gguf`/`.ckpt`/`.onnx`/`.npy`/`.npz`/`.pkl`), `WC_PRIV=0`, `CRLF=0`, `0` symlinks, `0` `.lake`/`__pycache__`.
  - `AST_ASSERTS=0` (`0` `ast.Assert` nodes across all `4` Python files: `exact_oracle.py` `431L`, `run_real_model_replay.py` `659L`, `test_mutations.py` `345L`, `verify_study_cpu.py` `513L`).
  - `HYGIENE_HITS=0` across all `19` new files, `PR_178_BODY.md`, and added deltas of `docs/{data.json,hub.html}` (`0` secrets/tokens, `0` user home-dir paths, `0` internal IDs [`EXP-*`, `SOP-*`, `LPI-*`, `P617`, `WEAVE-*`, `AUDIT-*`, `#7xxx`, `#45xx`, `Track S*`, `CS-*`, `KG-*`, `VIBE-E*`, `SGHA*`], `0` AI-model/CLI/agent names, `0` `TODO`/`FIXME`/`XXX`/`HACK`).

---

## 3. Findings & Nits (Blinded Reviewer + Independent Mechanical Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **M1** | **minor** | Blinded + Mech | `.github/workflows/verify-hadamard-dc-separation.yml:55-57` vs `verify_study_cpu.py:494`, `PR_178_BODY.md`, `verification_receipt.json:26` | **CI does not invoke `--run-lean`:** GitHub Actions runs `verify_study_cpu.py --run-c11 --check-receipts` (which statically checks the `95`-theorem manifest and `axioms.log` constructive allowlist, returning `"leanchecker_fresh_rc": null`), while omitting `--run-lean`. Thus `lake build` and `leanchecker --fresh` RC 0 (reported in `PR_178_BODY.md`, `README.md`, `STUDY.md`, `verification_receipt.json`) are locally verified rather than CI-recompiled. All 95 proofs were manually verified `decide`-only with zero `sorry`/`axiom`/`native_decide`/`unsafe`. |
| **M2** | **minor** | Blinded + Mech | `STUDY.md:127`, `PR_178_BODY.md` vs `verify_study_cpu.py:84-87, 380-424` & `real_model_replay_results.json` | **`SmolLM2-360M` 32-layer permutation p-values not machine-checked or serialized:** `STUDY.md:127` reports two-sided permutation `p = 0.499` (`fwht_pad_cent`) and `p = 0.990` (`fwht_512_cent`) plus `27/32` layers improved, whereas `paired_signflip_p_exact()` caps at `n <= 16` and `verify_real_model_replay()` recomputes p-values only for 12-layer `e5-small`. Independent 50,000-draw Monte Carlo sign-flip check on the committed 32-layer JSON confirms the numbers (`p = 0.5007`, `p = 0.9903`, `27/32` layers positive); adding a deterministic seeded permutation check to `verify_study_cpu.py` would close the gap. |
| **M3** | **minor** | Blinded + Mech | `STUDY.md:125, 127`, `README.md:17`, `PR_178_BODY.md` vs `real_model_replay_results.json` summary blocks | **Rounded-display ratio artifacts (`314x` vs `309.25x`; `12.15x` vs `12.14x`):** `STUDY.md:127` writes `SmolLM2-360M` DC share is `314x` smaller than `e5-small`, computed from rounded 2-decimal percentages (`12.56 / 0.04 = 314.0`), whereas unrounded summary JSON yields `0.125556 / 0.000406 = 309.25x` (`309.47x` from full-precision per-layer means). Similarly, `12.15x` softmax KL reduction (`STUDY.md:125`) comes from rounded `0.008226 / 0.000677 = 12.1507x`, whereas unrounded JSON yields `0.0082258 / 0.00067738 = 12.1436x` (`12.14x`). Cosmetic only. |
| **M4** | **minor** | Mech | `STUDY.md:127` vs `real_model_replay_results.json` (`smollm2_360m_swiglu.layers[3, 13]`) | **Ambiguous phrasing on `SmolLM2-360M` Layer 13 unrotated SNR:** `STUDY.md:127` states *"Two layers (Layer 3 at `31.67` vs `28.81 dB` and Layer 13 at `25.46` vs `24.04 dB`) contain near-1-sparse massive-activation tokens where unrotated INT4 already exceeds `30–42 dB`"*. In `real_model_replay_results.json`, Layer 3 indeed has layer-level `unrot = 42.043 dB` (`> 42 dB`), whereas Layer 13's layer-level `unrot` is `15.369 dB` (with `fwht_pad_uncent = 25.456 dB`, `fwht_pad_cent = 24.038 dB`). Clarify that `42.04 dB` is Layer 3's layer-level `unrot` SNR while Layer 13's layer-level `unrot` is `15.37 dB` (high SNR on individual massive-activation tokens / rotated arms). |
| **I1** | **info** | Blinded + Mech | `test_mutations.py:182-209` | **`M14–M18` check inline `Fraction` constants rather than calling `exact_oracle.py`:** Mutants `M14`–`M18` verify standalone `Fraction` arithmetic expressions (`24 != 5`, `1/4` bpw, `16` bits, `9/256`, `256/256`) rather than mutating calls into `exact_oracle.py` functions; the remaining `21/26` mutants (`M01–M13`, `M19–M26`) genuinely violate `exact_oracle` operators. Easy future hardening. |
| **I2** | **info** | Blinded + Mech | `test_mutations.py:121-130, 294` vs `HadamardDCSeparationCert.lean:1073-1094` | **Aligned cross-half swap `(0, 8)` coverage:** Verified in `test_mutations.py` (`M06_mirrored_half_swap_0_8`) and `exact_oracle.py`, while `HadamardDCSeparationCert.lean` formally proves `H16_cyclicShift1` and `H16_oddSwap09`. Consistent with prose claims. |
| **I3** | **info** | Blinded + Mech | `real_model_replay_results.json:3, 759, 2636, 2641-2644` | **Offline JSON replay & RSS attribution:** `run_real_model_replay.py` requires local HF cache and is not re-executed in CI (committed JSON is verified). Reported `316.23 MiB` peak RSS is honestly labeled as `peak_any_process_rss_mib` driven by the `e5-small` tokenizer child (`316.23 MiB`; parent peak `225.98 MiB`; `SmolLM2` tokenizer child `143.65 MiB`), well within the `400.0 MiB` budget. |

---

## 4. Digit-by-Digit Parity Matrix (`PR_178_BODY.md` vs `README.md` vs `STUDY.md` vs Sealed JSONs)

| Metric / Claim | Sealed JSON / Independent Recomputation | `README.md` / `STUDY.md` | `PR_178_BODY.md` | Status |
| :--- | :--- | :--- | :--- | :---: |
| Lean `4.36.0` manifest & axioms | `95` public theorems (`14` `[]`, `81` `[propext, Quot.sound]`, `0` forbidden), `Cert == VerifyAxioms == axioms.log` | Exact | Exact | EXACT (`M1` CI note) |
| 5-way exact parity (`exact_oracle.py` == C11 `-O3` == ASan/UBSan) | `1,109 B`, `0 B` stderr, `SHA-256 b2b52d08b2941ed9d0e2fe60056f84f52fb0c8c92dbcad3b6ee823b677b60fe4` | Exact | Exact | EXACT |
| Semantic mutation suite (`test_mutations.py`) | `26/26` (`100%`) killed across 3x `-I`, `2,272 B`, `SHA-256 67fdf45dba...b4a` | Exact | Exact | EXACT (`I1`) |
| Grouped `H_64` ratios & FP16 scale savings | Power ratios `[4, 12, 24, 48]` for `K in {256, 768, 1536, 3072}`; `16/32 -> 16/64` saves `1/4` bpw (`16` bits / 64 weights) | Exact | Exact | EXACT |
| Dyadic `A=D` lift (`16` seeds, `synthetic_results.json`) | `sylvester_h16=0.000000`, `had163_row=0.000000`, `h16_odd_swap09=0.020954` (`[0.008079, 0.051335]`), `had163_transpose=0.283351` (`[0.219226, 0.349596]`); witnesses `l1=864` diag / `1008` sym | Exact | Exact | EXACT |
| Synthetic Act INT4 SNR (`16` seeds, `K=256`, `synthetic_results.json` regenerated bit-exact `13ddefe0...fc4`) | GELU (`mu/sigma=0.630`): `unrot 12.839`, `fwht_uncent 9.044`, `grouped_h64 13.413`, `had163t_cent 18.426`, `fwht_cent 19.709`; ReLU (`0.816`): `14.127 / 7.602 / 12.343 / 19.320 / 20.422`; SwiGLU (`0.134`): `13.682 / 19.668 / 19.609 / 16.942 / 21.791` | Exact (all 21 cells + std) | — | EXACT |
| Synthetic Joint W4A4 (`PC-WSC+DRQ` + centred `FWHT`) | GELU `18.062 dB` (`+0.898` best single, `+6.608` null, `+9.199` uncent joint); ReLU `18.626 dB` (`+0.844` best single, `+6.326` null, `+11.192` uncent joint); SwiGLU `20.367 dB` (`+3.775` best single, `+9.494` null); `12/12` `p_holm=1.831e-4` | Exact (all 33 cells) | Exact | EXACT |
| Real-model `multilingual-e5-small` (12L GELU, `K=1536`, `282` tok) | `13.91%` pos, `global_mu=-0.0453`, `mean_tok |mu|/sigma=0.3449`, DC `12.56%` (L10 `37.38%`, `3.359 -> 19.932 dB` `+16.572 dB`; L11 DC `0.40%`, `h64 16.098` vs `pad_u 17.949` vs `pad_c 18.322`); mean `+9.6918 dB` (`12/12`, `p=2.441e-4`), `+4.240 dB` over `grouped_h64_uncent`, KL `0.0082258 -> 0.00067738` (`12.144x`) | Exact (`M3` `12.15x`) | Exact (`M3`) | EXACT (`M3`) |
| Real-model `SmolLM2-360M` (32L SwiGLU, `K=2560`, `214` tok) | `50.05%` pos, `global_mu=-0.00031`, DC `0.0406%` (`309.25x` smaller); `fwht_pad_cent - uncent = -0.1320 dB` (`27/32` pos, MC `p=0.5007`), `fwht_512 = -0.0293 dB` (MC `p=0.9903`); L3 `31.666 -> 28.811` (`unrot 42.043`), L13 `25.456 -> 24.038` (`unrot 15.369`); `peak_any_process_rss_mib=316.23 MiB` | Exact (`M2`, `M3` `314x`, `M4` L13) | Exact (`M2`) | EXACT (`M2`–`M4`) |
| Hub updates (`docs/data.json`, `docs/hub.html`) | `docs/data.json` `+5/-0` sorted entry; `docs/hub.html` `37 -> 38` folders + sorted row; `site hub check/hub-check` GREEN (`13s`) | Exact | Exact | EXACT |

---

## 5. Blinded Reviewer Raw Summary Excerpt (`vibe/mistral-large-4-0`)

> **VERDICT: PASS_WITH_NITS** — Blockers: 0, Majors: 0, Minors: 3, Info: 3
>
> All 22 files have now been read end-to-end (`60` `file_system.read_file` calls, `0` bash/write calls).
>
> **Bottom line:** the mathematical claims, formal artifacts, parity harness, mutation suite, and every numerical claim I recomputed check out. The three minors concern enforcement scope (Lean not run in CI, 32-layer p-values unverified, one rounded ratio), none of which undermines the core results.
