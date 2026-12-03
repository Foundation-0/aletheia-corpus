# Receipt: `opti-build-v1` — `Foundation-0/wc-opti` v1 Build, CPU/Parity/Lean Verification & Push

- **Agent:** `opti-build-v1` (CPU-only `K-06`, `CUDA_VISIBLE_DEVICES=""`, zero local GPU usage, zero Claude `H4`, zero touches to `.venvs/aletheia-gpu`)
- **Timestamp (UTC):** `2026-12-03T05:37Z`
- **Target Repo:** `Foundation-0/wc-opti` (`isPrivate == true`, branch `main`)
- **Pushed Commit SHA:** `3b8817319f1f0749c7a0962aa7b7eaea73031a3a` (cleanly rebased onto `1144c6a`)
- **Pinned Upstream HALO Base:** `whitecircle/halo@competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`, `v1.3.0`)
- **Issue #2 Comment URL:** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7368937440`

## Deliverables Landed (`19` files changed, `2,240+` lines)
- **Baseline Audit:** `docs/BASELINE_AUDIT.md` (exact `v1.3.0` file/line anchors, official `rows.yaml` `cpu16` baselines, `Inkling-2-Mini` 12.8k H200 GLU OOM finding).
- **Modular `<150 LoC` Overlay (`src/wc_opti/`, Apache-2.0, toggleable):**
  - `__init__.py` (`81` lines)
  - `pack_parity.py` (`86` lines)
  - `frozen_bank_cache.py` (`135` lines)
  - `silitok_pack.py` (`142` lines)
  - `nvml_harness.py` (`143` lines)
  - `glu_combine.py` (`148` lines)
- **Cloud Launch Harnesses (`infra/`):**
  - `infra/modal_opti_bench.py`: `H100`/`H200`/`B200`/`B300`, official `public.ecr.aws/whitecircle/halo:{hopper,blackwell}-1.3.0`, persistent `modal.Volume("wc-opti-cache")` mounted at `/vol` (`HF_HOME`, `HF_DATASETS_CACHE`, `UV_CACHE_DIR`, `TORCHINDUCTOR_CACHE_DIR`, `TRITON_CACHE_DIR`, `HALO_SCRATCH`), frugal default `timeout=600` (`max<=1740s`), `--dry-run` verified PASS.
  - `infra/nebius_run.sh`: matching Docker/cache/timeout launcher, `--dry-run` verified PASS.
- **Pure-`Init` Lean `4.36.0` Equivalence Certificates (`lean/`):**
  - `lean/OptiEquiv.lean`, `lean/VerifyAxioms.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` (`packages = []`).
  - Live `lake build` PASS (`0` warnings), `lake env leanchecker --fresh OptiEquiv` PASS, `#print axioms`: `14/14` theorems `<= [propext, Quot.sound]` (`7/14` zero axioms, `6/14` `[propext]`, `1/14` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`).
- **Day-1 CPU Packing, Parity & Cache Results (`scripts/bench_day1_cpu.py`, `results/`):**
  - `silitok_pack` Arrow/NumPy BFD (`20,000` FineWeb-like docs, `17,033,889` tokens, `4,172` packed rows, `max_length=4096`, `batch_rows=1000`, `3x` repeats): **`1.9964 s -> 0.1371 s` (`14.56x` E2E speedup, `145,895 rows/s`, `124.26 M tok/s`; `5.95x` vs list-only)** with **100% bit-exact** HALO `digest_rows` SHA-256 (`d4d0761650913fdfce5a1b1a75de0b9c38e49a084613a07001cdbefd51d74816`).
  - `silitok` `BOS=2` + vocab check (`20k` docs): **`0.5745 s -> 0.0081 s` (`70.91x`)**.
  - `glu_combine` CPU autograd parity: `Inkling2SoftcappedSwiGLU` FP32 (`max|Δfwd|=0.0`, `max|Δgrad|=4.77e-7`, `cos=1.0`), BF16 (`max|Δfwd|=0.0`, `max|Δgrad|=2.98e-8`, `cos=1.0`); `EPGptOssMoELayer` `#267` 1-GEMM + bias FP32 (`max|Δfwd|=0.0`, `max|Δgrad_w|=0.0`, `max|Δgrad_b|=0.0`, `max|Δgrad_x|=1.43e-6`); `Gemma4` `geglu_tanh_packed` (`max|Δfwd|=0.0`, `max|Δgrad|=0.0`).
  - `FrozenBankCache` 3-pass NVFP4 (`16` layers × `3` passes): **`0.0070 s -> 0.0021 s` (`3.34x`, `66.7%` hit rate, `max|Δ|=0.0`)**.

## Deterministic & Safety Gates
- **`3x -I -B` Test Suite (`tests/test_opti_v1.py`, `8/8` tests incl. R5 negative controls & `<150 LoC` gate):**
  - System Python `3.14.8`: `-I -B` PASS, `-I -O -B` PASS, `-I -B -W error` PASS.
  - Isolated CPU venv Python `3.12.16` (`numpy 2.5.5`, `pyarrow 26.0.1`, `torch 2.15.0+cpu`): `-I -B` PASS, `-I -O -B` PASS, `-I -B -W error` PASS.
- **`aletheia audit-check`:**
  - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-opti" --safety-scan --include-host-hygiene` -> `PASS` (`28` files scanned, `0` leaks, `0` bare asserts, `0` unseeded RNG, `0` CRLF, `0` pycache, `0` path findings, `0` safety findings).
  - Re-checked with `--lean-audit --allow-project-import OptiEquiv` -> `PASS` (`2` Lean files, `0` findings, `0` notices).

## Cloud Auth Status
- **Modal (`modal` CLI `1.7.0`):** Active profile `mlabs` confirmed via `modal profile list`; no paid GPU runs executed in v1 (ready for `modal run infra/modal_opti_bench.py --gpu H200 --row inkling2-mini-sft-lora-1gpu --timeout 600` when team approves).
- **Nebius:** Requires Nebius VM/SSH + Docker GPU host with `public.ecr.aws/whitecircle/halo:{hopper,blackwell}-1.3.0` pull access (`bash infra/nebius_run.sh`).
