# Shipping Brief: Moissanite-Labs/kernels — ComplexSpinor Priority Eviction 128K Study

## Mission (Execute Autonomously — Pre-Approved Internal Org PR)

Package and ship the completed, verified `ASTRA-40-GPU` CUDA study (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra40_gpu_priority_eviction_128k/`) as a clean, lean, self-contained PR to **`Moissanite-Labs/kernels`** under:

- **Branch:** `feat/complexspinor-priority-eviction-128k` (branched from fresh `origin/main`)
- **Directory:** `studies/complexspinor-priority-eviction-128k/`
- **Receipt to write upon completion:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRIORITY_128K_SHIP_RECEIPT.md`

Model the packaging structure, standalone CPU verification design, `WEIGHTS=0` hygiene, and `< 2 MiB` compactness after `Moissanite-Labs/kernels` PR #98 (`studies/complexspinor-precast-bf16-64k/`, receipt at `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRECAST_64K_SHIP_RECEIPT.md`).

---

## Mandatory Packaging & Size Discipline

1. **Stage in `$HOME/.cache/pr_stage/kernels_priority_128k/`** (NEVER `/tmp`). Clone `Moissanite-Labs/kernels` fresh from `origin/main`, create branch `feat/complexspinor-priority-eviction-128k`, and populate `studies/complexspinor-priority-eviction-128k/`.
2. **`WEIGHTS=0` and `< 2 MiB` total package size:**
   - **INCLUDE:**
     - The CUDA source (`nl5_priority.cu`, `compile.sh`), clean Python source files (sanitized of any internal IDs or host paths if present), the SVG figure (`PRIORITY_EVICTION_128K.svg`), and all compact CSV/JSON evidence tables (`ARCHIVE.csv`, `A_REPLICATION.csv`, `CUTS.csv`, `G5.csv`, `HISTOGRAM.csv`, `LONG.csv`, `LONG_SEEDS.csv`, `MARGINS.csv`, `NO_DRIFT.csv`, `ONLINE.csv`, `OVERFLOW.csv`, `OVERWRITE.csv`, `PARITY.csv`, `POOLED.csv`, `PROBES.csv`, `RELATIONS.csv`, `SERVING.csv`, `TAIL.csv`, `TIMING.csv`, `WORKERS.csv`, `WORKER_ENERGY.csv`, `DECISIONS.json`, `MUTATIONS.json`, sanitized public `PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `R4.json`).
     - **OMIT** `raw/` (20 MB), `.cache/` (27 MB), `build/` (1.3 MB), `*.log`, `BRIEF_*.md`, and any `.npz`/`.pt`/`.pth`/`.bin`/`.so`/`.cubin`/`.ptx`/`.gz` files.
     - **OMIT raw `DEVICE_OPS.csv` (4.4 MB)** and replace it with a compact exact deterministic summary `DEVICE_OPS_SUMMARY.csv` (preserving per-arm, per-batch median/min/max device op counts and total rows + SHA-256 of the full local `DEVICE_OPS.csv` documented in `REPORT.md` and `REPRODUCE.md`).
     - Verify the entire `studies/complexspinor-priority-eviction-128k/` directory is strictly `< 2 MiB` (target `~700 KB–1.2 MB`).
3. **Standalone Pure-Stdlib CPU Verification (`verify_study.py` + `mutate_study.py`):**
   - Because the local `verify_astra40_gpu.py` reads local `raw/` and sibling `../astra38_gpu_precast_pareto_64k/inputs/`, build a **fully self-contained pure-stdlib** `verify_study.py` and `mutate_study.py` inside `studies/complexspinor-priority-eviction-128k/` (zero bare `assert`s — verify via `ast`; zero non-stdlib imports; `CUDA_VISIBLE_DEVICES=""`) that independently verify EVERY claimed metric directly from the shipped CSV/JSON/manifest files:
     - Recompute all long-context exact hit rates (`16K / 32K / 64K / 128K`: `FIFO-32` `95.31% / 93.06% / 16.75% / 7.12%`, `MINMARG-32` `95.31% / 94.27% / 58.07% / 19.88%`, `FIFO-128` and `MINMARG-128` `95.31% / 95.31% / 95.40% / 95.57%`, `TAU-MINMARG-32` `95.31% / 94.27% / 58.07% / 19.88%`, matching unlimited replay `1,098 / 1,098 / 1,099 / 1,101` at `128` slots).
     - Verify write/eviction accounting (`18,047` exact facts, `53,678` prose writes, `30,456` FIFO-32 evictions vs `0` FIFO-128 evictions at `128K`), discrete 3-margin-per-seed collapse (`HISTOGRAM.csv` / `MARGINS.csv` / `TAIL.csv` `1,152/1,152` crossover at `64K` and `128K`), relation retention (`mentor 0.96%`, `partner 43.25%`, `friend 95.76%` at `128K` with `32` slots).
     - Verify adversarial tests (`167/167` lower-margin hits updated & answered, `40`/`48` genuine overflow retention `96/120` & `96/144` at `M=32` vs `120/120` & `144/144` at `M=128`, `0` drift on all `2,446` eligible 32-slot & `4,608` 128-slot prompts).
     - Verify archived `2K-4K` (`7,581/7,680`, `10/10 G2`, `22/22 G5`, `240/240` cuts) and `4K-8K` (`7,573/7,680`, `10/10 G2`, `22/22 G5`, `240/240` cuts) zero-regression across all five readers.
     - Recompute all pooled CUDA-graph serving throughput, latency, peak allocation, NVML power, and `tok/J` rates from `SERVING.csv` and verify `15/15` seed-batch and `5/5` pooled strict simultaneous wins against `A-precast` for all five readers (`FIFO-128` `316,737.7 tok/s`, `5,761.56 tok/J`, `44.087 MiB` vs `A-precast` `5,996.5 tok/s`, `75.15 tok/J`, `4,136.161 MiB` at `B=128`; `MINMARG-32` `51.98x` tok/s, `75.60x` tok/J vs `A-precast`).
     - Verify parity (`0` discrete diffs across `335,520` checked serving bytes and `283,115,520` long replay positions per reader), clean GPU teardown (`<= 2 MiB` post-exit across all `9` workers), board energy (`103,545.407 J` / `28.7626 Wh`), AST zero bare `assert`s, `WEIGHTS=0`, and `SHA256SUMS` integrity.
   - `mutate_study.py` must execute `>= 64` distinct in-memory semantic/CSV/manifest/hygiene mutation families and kill `100%` (`0` survivors).
   - Run **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""`) on BOTH `verify_study.py` and `mutate_study.py`: exit `0`, `0` stderr bytes, byte-identical stdout, sealed in `R4_STANDALONE.json` and `SHA256SUMS` (sorted `LC_ALL=C`, relative paths, verified `sha256sum -c`).

---

## Mandatory External Writing (`apros`, SOP-24) & Zero-Leak Hygiene

Before writing `README.md`, `REPORT.md`, `REPRODUCE.md`, or the PR body, **read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`** and follow it strictly.

1. Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, `REPRODUCE.md`, the staged PR body, AND the live PR body re-fetched via `gh pr view <N> --json body` — require **`0` failures, `0` warnings**!
2. **ZERO leaks across EVERY staged file and PR body:**
   - Zero `/home/<user>` or username paths.
   - Zero internal IDs (`ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-[0-9]`, `Track S`, `AUDIT-`, `TASK-`, `#45xx`). Note: rename `ASTRA40_GPU_REPORT.md` to `REPORT.md`, rename any internal references like `ASTRA-40` / `ASTRA-38` to descriptive public names (e.g., "this study", "the prior BF16 pre-cast study (PR #98)"), and keep original preregistration/lock/decision SHA-256 hashes faithfully documented!
   - Zero model/vendor/CLI names in prose.
   - Zero em/en dashes (`—`, `–`) or `@`-mentions in prose.
   - State NVML board energy cleanly with scope disclaimer (monitored GPU board intervals only, excluding host CPU/DRAM/PSU losses).
   - End the GitHub PR body with the exact line: `Posted via an automated research workflow on behalf of ahrazzle.`
3. Ensure `WEIGHTS=0` (and verify no `__pycache__`, no `.pyc`, no hidden `.cache/`).

---

## Push, Open PR, Fresh-Clone Verify, Clean Staging, Write Receipt

1. Push `feat/complexspinor-priority-eviction-128k` to `origin` and open the PR on `Moissanite-Labs/kernels` with a concise, honest, `apros 0/0`-verified body (clearly highlighting both the `FIFO-128` `95.57%` 128K streaming win matching unlimited replay AND the honest negative/inversion discovery that the frozen 9-input hard-count event MLP collapses period-ended write margins to 3 discrete values per seed, explaining why `MINMARG-32` stopped at `58.07%` / `19.88%` and why continuous pre-argmax pointer-span confidence is the next architectural lever!).
2. Re-fetch the live PR body via `gh pr view <N> --json body --jq .body`, run `verify_apros_gate.py --dupes --strict` and leak checks on it.
3. Fresh-clone (`git clone --depth 1 --branch feat/complexspinor-priority-eviction-128k`) into `$HOME/.cache/pr_stage/kernels_priority_128k_verify/`, run `sha256sum -c SHA256SUMS` (`100%` OK), run 3x R4 on `verify_study.py` and `mutate_study.py`, and run a full zero-leak scan across the fresh clone.
4. Delete BOTH `$HOME/.cache/pr_stage/kernels_priority_128k/` and `$HOME/.cache/pr_stage/kernels_priority_128k_verify/` after verification passes.
5. Write a concise, complete receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/KERNELS_PRIORITY_128K_SHIP_RECEIPT.md` containing: PR URL, branch, commit SHA, file count, total size, `WEIGHTS=0` confirmation, standalone `verify_study.py` + `mutate_study.py` 3x R4 SHA-256 digests, `apros 0/0` staged & live check, zero-leak scan result, fresh-clone `SHA256SUMS` result, and staging cleanup confirmation.
