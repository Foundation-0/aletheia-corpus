# Moissanite Labs Public Interpretability Repository Promotion Receipt (`Moissanite-Labs/transverse-interp`)

- **Author Role:** `@mlabs-interp-ship` (`profiles/shipper.md` + `profiles/engineer.md`, strictly CPU-only, 0 GPU/weights)
- **Timestamp (UTC):** `2026-12-02T19:29:00Z`
- **Public Repository URL:** https://github.com/Moissanite-Labs/transverse-interp (`isPrivate == false`, License: `MIT`, `45` files, `3.94 MiB`)
- **Default Branch & Final Head SHA:** `main` @ `5fda40778408b06f3490d1b74bb589bca25c5b96` (initial root commit `b54983908bebd74f96efaff5dfda12a288ff4f99`)
- **Breakthrough & Roadmap Tracker Issue (`SOP-15`):** https://github.com/Moissanite-Labs/transverse-interp/issues/1
- **Local Clone Path:** `$HOME/Projects/transverse-interp`
- **Source Track Immutability:** `0` edits to `$HOME/Projects/expedition/track-s261-transverse-interpretability/` (`git status --short track-s261-transverse-interpretability/` empty).

---

## 1. Public Pre-Flight & CodeQL Default-Setup Guard (`SOP-14`)

| Repository | `isPrivate` | License | `code-scanning/default-setup` | Action Taken |
| :--- | :---: | :---: | :---: | :--- |
| `Moissanite-Labs/transverse-interp` | `false` | `MIT` | `not-configured` | Shipped custom `.github/workflows/codeql.yml` (`python` + `actions`, zero SARIF conflict) |

---

## 2. Packaged Sealed Interpretability Arms (`4 / 4`, Strictly Self-Contained)

| Public Folder | Sealed Source Arm (`0 P0 \| 0 P1`) | Verification Scope | Key Anchors (`verdict.json` SHA-256) |
| :--- | :--- | :--- | :--- |
| `theory-lean/` | `arm1_smooth_dag_theory` | `191/191` Pure-`Init` Lean `4.36.0` decls (`packages=[]`, `151` zero-axiom, `6` `propext`, `34` `propext+Quot.sound`, `0` `Classical.choice`/`sorryAx`/`bv_decide`), `Decimal(96)` smooth/gated proofs, `6` R5 + `23` tamper controls | `4d3d831bf8100289e9173860fa4a6a22a0e237cf9f84f30e3ffe1e28fc26bbc6` |
| `superposition-grokking/` | `arm2_superposition_grokking` | Verbatim `raw_2a` & `raw_2b` empirical arrays (`d in {8,16,32}`, `p in {97,113}`, ReLU & GELU, 3 controls, Welch/perm/Hedges stats, SAE comparison + honest crowding/smooth ceilings), full `--check` & `--test` | `c7c60d63baddb7f7e0998255c6b700423cd1328e9b2972fc34c667f2a8a504e4` |
| `real-llm-tomography/` | `arm3_real_llm_tomography` | All `7` guarded GPU run receipts (`Inkling-2-Mini` Silqing V2 `.slqi` & FormA, `Gemma-4-E2B-it` BF16 & SiliGemma V2 `.slgb`, `Qwen2.5-1.5B` Base/Inst + `SiliQwen 2.0` `.slqw`), honest causal negative (`EAP-IG` wins `9/9` native ablation AUC) + pending-audit Arm 3C `tr_eap` steering confound note in `README.md`, offline `--check` & `--test` | `9d8e995301c1c35ef211388114b8a0de8ac00d3c561bc3b1474d924bb6f0237f` |
| `platos-key-base-instruct/` | `arm3b_platos_key_bridge` | All `5` guarded GPU/CPU stage receipts (`Qwen2.5-1.5B` Base$\leftrightarrow$Instruct bridge, `56/56` `k=m` disclosure, `mKNN` anti-correlation $\rho_s = -0.7253 / -0.6825$, prefix-KV `L0..L19` dominance finding), offline `--check` & `--test` | `13e494037e3104c6f665bfb53541364bb003e4027cec24f24fd107a75db781f4` |

*(Unsealed active arms `arm3c_innercv_curl_and_crossfamily` [R1 `NEEDS-FIX`] and `arm3d_whitened_platos_key` [active] were intentionally NOT packaged; their status and Arm 3C's `tr_eap` steering confound are honestly disclosed in `README.md` and tracked in issue `#1`.)*

---

## 3. Local & Live GitHub Actions Verification Matrix

- **Local `aletheia audit-check` (`--safety-scan --lean-audit --allow-project-import TransverseDAG`):** **`PASS`** (`45` files scanned, `6` `.py`, `17` `.json`, `6` `.lean`; `0` CRLF, `0` `__pycache__`, `0` `.lake`, `0` host/secret leaks, `0` bare asserts, `0` JSON errors, `0` Lean findings, `0` safety findings).
- **Local `make test-hygiene` (3x `-I` parity):** **`PASS`** (`45/45` files, `0` internal IDs `Track S*/EXP-Q*/Q129/KG-*/KG_*/SOP-*/CS-*/K-0*/AUDIT-*/#4xxx/#5xxx/expedition/track-`, `0` host paths, `0` binaries/weights).
- **Local `make lean`:** **`PASS`** (cold `/tmp` Lean `4.36.0` `lake build` 0 warnings + `lake env leanchecker --fresh TransverseDAG` + `VerifyAxioms.lean` `191/191` decls).
- **Local `make verify-theory` & `make verify-arms` (3x `-I` bit-identical across `-I -B -W error`, `-I -B`, `-I -O -B`):** **`PASS`** across all `4` arms (verified with empty `HOME` / zero HF cache).
- **Live GitHub Actions CI (`main @ 5fda40778408`):** **`7 / 7` jobs GREEN**
  - **Transverse Interp Verification CI** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/46951927177): **`success`** (`hygiene-and-theory-python` 3.11 / 3.12 / 3.13, `lean436-formal-kernel`, `empirical-arms-cpu-verify` all `success`).
  - **CodeQL** (https://github.com/Moissanite-Labs/transverse-interp/actions/runs/46951927000): **`success`** (`Analyze (python)`, `Analyze (actions)` both `success`).

---

## 4. Key Anchored File SHA-256 Digests (`main @ 5fda40778408`)

- `README.md`: `cb7cccb48209b418ef44cd26af285f8a9caec631235b4fd08f9a0ea8ea06f93d`
- `tests/run_checks.py`: `8fde164a30e0320206c39f8b03437c034e58e0cdd6a20b2c78f2d7c900d02728`
- `theory-lean/verdict.json`: `4d3d831bf8100289e9173860fa4a6a22a0e237cf9f84f30e3ffe1e28fc26bbc6`
- `superposition-grokking/verdict.json`: `c7c60d63baddb7f7e0998255c6b700423cd1328e9b2972fc34c667f2a8a504e4`
- `real-llm-tomography/verdict.json`: `9d8e995301c1c35ef211388114b8a0de8ac00d3c561bc3b1474d924bb6f0237f`
- `platos-key-base-instruct/verdict.json`: `13e494037e3104c6f665bfb53541364bb003e4027cec24f24fd107a75db781f4`
