# `tokgroup-ship-forge` GitHub & Hugging Face Release Receipt (`[PRE-AUDIT / LIVE-PREVIEW]`)

- **Date (UTC):** `2026-12-05`
- **Directive Alignment:** Built, verified, staged, and published live under `[PRE-AUDIT / LIVE-PREVIEW]` per `#6402`, `#6408` (B2 Pro default strictly `K=1` LoRA; `--enable-sililoop` opt-in for future BF16/`4.125 bpw` only), and `#6409` (publish-first-then-audit standing order after full local hygiene/integrity gates PASS).
- **Guardrails Verified:** `0` secrets, `0` host paths, `0` internal IDs in all 3 public release targets, `0` bare `assert`s, `PYCACHE=0`, `WEIGHTS=0` in git repos & `$HOME/Projects/expedition/`, `3x -I` bit-exact parity (`-I -B`, `-I -O -B`, `-I -B -W error`), strict Law-4 separation of real `Qwen/Qwen4-35B-A3B@849378c8` tokenizer measurements vs. controlled synthetic weight-regime benchmarks (`Reg-A`/`Reg-B`, `15/15` blind seeds), and explicit note that live real-`layers.1.ple` weight validation & full `SiliQwen-4-35B-A3B-8GB-B2-Pro` quantization run on cloud silicon next.

---

## 1. GitHub Package 1 — `Moissanite-Labs/tokenpage` (LIVE PR `#14`)

- **Live PR:** `https://github.com/Moissanite-Labs/tokenpage/pull/14` (`[PRE-AUDIT / LIVE-PREVIEW]`)
- **Branch / Commit:** `feat/qwen4-linguistic-ple-tokenpage` @ `8d4cfa19e429fd0decc4841bb4c1f01bcd975a1c` (off `origin/main` @ `81c752406e17`)
- **Files Added / Modified (9 files, `+4,134 / -1`):**
  - `tokenpage_ple/__init__.py`
  - `tokenpage_ple/linguistic_grouping.py` (`7` `TokenPage` code-pages + `Bayt al-Hikma` Arabic *rasm* & morphological clustering + dotless-*rasm* homography audit)
  - `tokenpage_ple/paging.py` (`L0`/`L1`/`L2_pure`/`L2_plus` bijections + N-Gram-Major `TokenPage` directory & locality evaluator)
  - `tokenpage_ple/slqw4ple.py` (`SLQW4PLE` 64-bit descriptor + 128-B `PLEOptHeaderV4` CRC-32/SHA-256 ABI + exact `Fraction` shifted `D4+(1/2)^4` 256-ball proof + `GL(128)^16` whitening + auto-gated `D4`/`E8` centroid-residual codec + `NullModem` RLE/entropy accounting)
  - `scripts/build_qwen4_clusters.py` (standalone deterministic `248,320`-token Parquet/JSON extractor)
  - `scripts/diagnose_real_qwen4_ple.py` (standalone streaming live GPU diagnostic for real `embed_tokens` + `layers.1.ple`)
  - `tests/test_tokenpage_ple.py` (`7` unit/parity/adversarial negative-control test suites)
  - `docs/QWEN4_LINGUISTIC_PLE_TOKENPAGE.md` & `README.md`
- **Verification Digests (`3x -I` Bit-Exact):**
  - `tests/test_tokenpage_ple.py`: `OK` across `-I -B`, `-I -O -B`, `-I -B -W error`
  - `scripts/build_qwen4_clusters.py --self-test` (`3x -I`): `1831c9cfb0dc2f1a522986aee7ef80a6ed3cd127814714659cb245ab50b87a27`
  - `scripts/diagnose_real_qwen4_ple.py --mock-selftest` (`3x -I`): `cc8615dc58ed4331745fa3791967c5257847ee3858d7b3727ee33dbed4fe1a85`
  - `aletheia audit-check <path> --safety-scan --include-host-hygiene`: **`9/9 PASS`** (`0` leaks, `0` bare asserts, `0` CRLF, `0` pycache)

---

## 2. GitHub Package 2 — `Moissanite-Labs/siliqwen` (LIVE PR `#5`)

- **Live PR:** `https://github.com/Moissanite-Labs/siliqwen/pull/5` (`[PRE-AUDIT / LIVE-PREVIEW]`)
- **Branch / Commits:** `feat/siliqwen4-bankai-8gb` @ `ff2cd23755af24757bfbbbc4fd61b1d7d3ce187f` (merge with `origin/main` `1fc096f` SiliQwen 3.0; feature commit `1b850c110e8007d5cc0cbbb1b9383f8133ae46b5` on top of `71b4ad73fcae`)
- **PR Diff vs `origin/main` (11 files, `+9,290 / -0`, zero SiliQwen 3.0 regressions):**
  - `siliqwen/siliqwen4_ple_tokgroup.py` (`SLQW4PLE` 64-bit ABI, 128-B `PLEOptHeaderV4`, shifted `D4+(1/2)^4` 256-ball proof, exact `B2 Pro + SLQW4PLE` & `Q5` QSA `8 GiB` budget oracles)
  - `siliqwen/siliqwen4_codecs.py` (`CODEC_D4_SHIFT256_H64`, `SLQW4PLE`/`Q5` flags, `PLE_LAYOUT_CENTROID_TOKENPAGE`, extended `compute_qwen4_8gb_budget` covering `159.99 MiB` GPU cache + `MXFP8` PLE proj, `6.56/5.96 GiB` Host RAM, and `128K` `8 GiB` VRAM `+44.36 MiB` free)
  - `siliqwen/siliqwen4_runtime.py` (Full `Q5` QSA Indexer: Block-4 pool-before-norm `D4+H64` `85 B/t` / `E8+H64` `165 B/t`, Hadamard-domain `DetReduce Fix A` `0`-ULP `ReLU` Top-K, Pre-RoPE normalized `D3`-EMA scan cache, opt-in `asym_bg_lambda=0.0`, `SLQW4PLE` header verification)
  - `siliqwen/siliqwen4_quant_packer.py` (`PLEOptConfig` `mxfp8_ple_proj` -> `CODEC_MXFP8_G32` on `ple_overhead_mat`, `slqw4ple_header_v4` manifest emission, `--ple-diagnostic-json` consumer)
  - `scripts/run_brev_siliqwen4_build.sh`, `scripts/diagnose_real_qwen4_ple.py`, `scripts/build_qwen4_clusters.py` (Turnkey 1-pass Brev `sm_120` builder: `B2 Pro` default strictly `K=1` LoRA, Step 1 runs `diagnose_real_qwen4_ple.py` `~60s` on real `layers.1.ple` and archives receipts before full `B2 Pro` packing)
  - `siliqwen/__init__.py`, `siliqwen/eval_siliqwen4_gates.py`, `tests/test_siliqwen4_cpu.py`, `tests/test_siliqwen4_torch.py`
- **Verification Digests:**
  - `3x -I` `--cpu-selftest`: `bfdc1d47808a8d57c5d233a68e7bc458e9e31559fe41070b4597d025226fa38b` (bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error`)
  - `3x -I` `tests/test_siliqwen4_cpu.py`: `OK` (`5/5` tests); `tests/test_siliqwen_v3_cpu.py`: `OK`
  - `--torch-selftest` (under `host_resource_guard.py --exec --min-mem-gib 4`): `cc6fd4596cbf9daab089cf1c0e24ecc00cf0f67c9d5efd7db07fc5fdbdc007e5`; `tests/test_siliqwen4_torch.py`: `OK`
  - `scripts/run_brev_siliqwen4_build.sh --dry-run`: `PASS` (all `6/6` Stage-0 checks PASS, `$0.00` cloud spend)
  - `aletheia audit-check <path> --safety-scan --include-host-hygiene`: **`10/10 PASS`** (`0` leaks, `0` bare asserts, `0` CRLF, `0` pycache)

---

## 3. Hugging Face Dataset Release — `ahrazzle/qwen4-linguistic-tokenpage-ple` (LIVE PUBLIC)

- **Live URL:** `https://huggingface.co/datasets/ahrazzle/qwen4-linguistic-tokenpage-ple`
- **Live Hub Verification:** `private=False`, Hub Commit SHA `97ca131b8d5dbece36aac15d4c9ecd5b73467589` (`PUBLISH_HF_ARTIFACT_COMPLETE=PASS`)
- **Local Staging Directory:** `$HOME/hf-releases/qwen4-linguistic-tokenpage-ple/` (`WEIGHTS=0` in `expedition/`)
- **Parquet Verification:** `data/qwen4_linguistic_clusters.parquet` (`5,635,645 B`, `248,320` rows x `14` typed columns, loads cleanly via `pyarrow 26.0.1`, exact bijections verified; `82,758` clusters, `35,068` multi-token = `80.79%`, `22.80%` Arabic dotless-*rasm* collision)
- **Complete `SHA256SUMS` (`sha256sum -c SHA256SUMS`: `8/8 OK`; `SHA256SUMS` sha256 `8a082fb8d207f88b4f90893699eb2693457513792fb80b69ada271702df7de3e`):**
  - `50cbab8a892c5f2993b8c7351a99182507472def3b1374558308605d99b86b32  LICENSE`
  - `33e4a36236c46538d90ee134e60986f1ca516f369e4190a5711dea6975aa6d4e  NOTICE`
  - `679f23fd3cbdf218a4c072842db4e2ac39f9e042d1f7abe8f167f2cfb531fb3c  README.md`
  - `416be945a45bc7aec7eb8a6b4546193a109e6888f64b21a8642ac0f49b709386  data/qwen4_cluster_summary.json`
  - `fafa18c09584883fd675062c35dde9f95a8476668113e17a73cb67ba9d8c83f6  data/qwen4_linguistic_clusters.parquet`
  - `8695822902d7d3416f34e743a266ec7a0665dbc160dc606ee546ed6f35ee3545  data/qwen4_slqw4ple_layout.json`
  - `9361673d5858cc960887b5cfc8ab9f0420c971cffb51f935ee6ebeb74071d331  scripts/build_qwen4_clusters.py`
  - `723862aedc5f649f32bda3ffc5a68fe2d2e88ecf1d0d64e729fb5f154ee521d2  scripts/diagnose_real_qwen4_ple.py`
- **Pre-Upload Gates (`publish_hf_artifact.sh` + `audit-check`):** `GATE_LICENSE=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS=PASS`, `8/8` text/code/JSON files `audit-check --safety-scan --include-host-hygiene PASS`.
