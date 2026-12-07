# Receipt: `opti-synth-v2` — `Foundation-0/wc-opti` Day-2 `P1/P2/P3` Synthesis + Simulated Submission

- **Date (UTC):** `2026-12-03`
- **Worker:** `opti-synth-v2` (CPU-only, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` local/cloud GPU launches)
- **Repository:** `Foundation-0/wc-opti` (`isPrivate: true`, `defaultBranch: main`)
- **Pushed Commit SHA:** `e764fc5049fc0de7fca69354d167d03cef5b8d01` (parent `9d77c37b3e39`, `14` files changed, `+1,820/-4`)
- **Pinned Upstream Base:** `whitecircle/halo@competition` (`v1.3.0`, `base_commit=2e91de0e3aab1387d608845ecc3ec119c7924775`)

---

## 1. Deliverables & Artifact Digests (`< 150 LoC`/module)

| Deliverable | Path (relative to `$HOME/Projects/wc-opti`) | LoC | SHA-256 |
|---|---|---:|---|
| Team Roadmap | `docs/SYNTHESIS_ROADMAP.md` | — | `fa05e841bc41236d5029c2e38cafad1fd8716a0f1ed8a2504cfb09f4d84cf323` |
| Submission Readiness Gate | `scripts/check_submission_readiness.py` | — | `5459f2f737d9fb15cc7a9fe843c2e1fdf53da0ccbd607672d18e5e3e2f37cfd6` |
| Simulated Submission Templates | `simulated_submission/{submission_opt_gpu.yaml,submission_opt_cpu16.yaml,SUBMISSION_TEMPLATE.md}` | — | `schema: 1`, `final_review: false`, `PASS` (`0` errors) |
| `P1` Single-Pass Arrow Tokenize+Pack | `src/wc_opti/arrow_tok_pack.py` | `147` | `2e3ce7c351ea66fc0f292069a635a29e1cacf75ebfc381ab57286bbaa2803d32` |
| `P2a` 2-Tier `FrozenBank` (LIFO + Kirchhoff) | `src/wc_opti/frozen_bank_v2.py` | `147` | `ccab786cf4d5d970b27d4fad4398182331c59dd73ec459633831c89c5b2c99f2` |
| `P2b` Column-Tiled `AttnRes` & `MsgGate` | `src/wc_opti/tiled_attnres.py` | `149` | `ad27b651690f261c48a3a2047c1bf87bd1314b0871df5ce84d20e5b3cc804b54` |
| `P3` Depth-1 `NodeTable` GRPO Tree Plan | `src/wc_opti/grpo_tree_plan.py` | `149` | `9f8468075875a7151c7d361fb26a4a4037874c4ff81029ca8ee209340b49f1f5` |
| Day-2 CPU Metrics JSON | `results/day2_synth_cpu_metrics.json` | — | `80569ce708b0f03aa768a6f1eae815b2052e450a2752e840ad32250cc8c46f81` |

---

## 2. Verified CPU Benchmarks & Exact Parity (`results/day2_synth_cpu_metrics.json`)

- **`P1` (`arrow_tok_pack.py`, Rust `tokenizers 0.23.3`, `8,000` docs / `1.176M` tokens, `B=2048`):**
  - `7,840 -> 4` tokenizer FFI calls, `3 -> 1` Arrow pass, **`digest_bit_exact: true`** (`content_sha256: 4c7df92576fe7afd0c46765684e0b12ee0690291313c0537ef433be01e07cdb3`).
  - Pinned single-thread (`TOKENIZERS_PARALLELISM=false`, `RAYON_NUM_THREADS=1`): **`1.26x`** (`1.0229s -> 0.8090s`, `9,888.7 rows/s`); single-process Rayon batch: **`4.13x`** (`1.0824s -> 0.2622s`).
- **`P2a` (`frozen_bank_v2.py`, `Inkling-2-Mini` `24L` `L6..17` `3x`-loop, `288` bank calls):**
  - **`288 -> 72` dequants (`-75.0%` overall)**: outer `m=1` **`-33.33%`** (`24` Tier-0 LIFO hits, **`0 B`** max inter-layer VRAM); looped `m=3` **`-88.89%`** (`192` Tier-1 Kirchhoff hits, `0` evictions, `m=1` never evicts `m=3`); **`max_abs_diff = 0.0` (`Δ=0`)**, `1.55x` CPU dequant speedup.
- **`P2b` (`tiled_attnres.py`, `triton 3.9.0` kernels parsed + exact tiled CPU autograd, `8x` tile buffer cut):**
  - `AttnRes`: **`max|Δfwd| = 0.0`**, **`max_rel_Δbwd = 6.17e-7`** (`max_abs_Δbwd = 5.72e-5` on `[1, 512, 8, 128]`, `cos > 0.999999`).
  - `MsgGate`: **`max|Δfwd| = 0.0`**, **`max|Δbwd| = 4.77e-7`**.
- **`P3` (`grpo_tree_plan.py`, Halo `NodeTable` split star-tree schedule, import-ready for `wc-spec`):**
  - Canonical `G=8, P=1024, L=512`: **`12,288 -> 5,120` tokens (`2.40x` compression)**.
  - CPU attention + leaf-only `lm_head` (`G=8, P=128, L=64`): **`1.45x`** (`2.05 ms -> 1.42 ms`), **`max|Δlogit| = 0.0`**, **`max|Δlogp| = 0.0`**, **`0.0`** sibling cross-talk.

---

## 3. Verification Gates & Collaborator Issue Comments

- **`3x -I -B` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** **PASS** across `tests/test_opti_v1.py` (`8/8` incl. `<150 LoC` check on all `12` `src/wc_opti/*.py` modules) and `tests/test_opti_synth_v2.py` (`5/5` incl. R5 negative controls).
- **Lean `4.36.0` (`lean/OptiEquiv.lean`):** Untouched, verified (`lake build` + `lake env lean VerifyAxioms.lean`: `14/14` theorems `<= [propext, Quot.sound]`), cleaned via `lake clean` (`ELF=0`, `WEIGHTS=0`, `PYCACHE=0`).
- **Submission Readiness (`scripts/check_submission_readiness.py`):** **PASS** (`files=44`, `total_bytes=318131`, `manifests=2`, `errors=0`).
- **Aletheia Hygiene (`aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene`):** **PASS** (`45` files scanned, `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `0` safety/path findings).
- **Collaborator Issue Comments (Private `Foundation-0/wc-opti`):**
  - Issue `#1`: `https://github.com/Foundation-0/wc-opti/issues/1#issuecomment-7371300812`
  - Issue `#2`: `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7371301488`
