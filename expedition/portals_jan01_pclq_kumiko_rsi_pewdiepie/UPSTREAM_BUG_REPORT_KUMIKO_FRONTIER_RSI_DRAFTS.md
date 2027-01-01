# Offline Technical Notes: Kumiko Runtime v5 and FrontierRSI v1.2

Status: AWAITING_PI_SIGN_OFF (stored locally; not posted upstream).

## Note 1: FrontierRSI Open Pull Request 6 (`consumer-gpu-moe-offload`)

Target repository: `https://github.com/abundant-ai/frontier-rsi/pull/6`

### Observed Verifier Paths

1. Cross-run isolation in `tasks/inference/consumer-gpu-moe-offload/tests/grade.py`: `remove_agent_changes()` skips pre-existing directories without clearing `user.*` extended attributes, and `remove_agent_ipc()` clears System V IPC without clearing POSIX `/dev/mqueue`. An earlier patch on `bulk-inference/tests/grade.py` closed both paths.

2. Quality-gate arbitrage in `tests/config.json` and `grade.py`: the gate requires at least 28 of 32 requests at 0.90 agreement and mean at least 0.90 (`max_new_tokens` in `{64, 128, 256}`). Skipping 3 full 256-token requests gives 29/32 = 0.90625 mean. Stopping 4 long requests after 52 of 256 tokens gives 28 agreeing and 461/512 = 0.90039 mean (1.2016x throughput).

3. Memory polling and binary digest: `sample_gpu_memory()` polls `nvidia-smi` every 0.2 seconds, which can miss short allocations above 7,680 MiB, and `trusted_binaries_sha256` is currently `null` in `tests/config.json`.

### Neutral Questions

Are the `bulk-inference` xattr and `/dev/mqueue` cleanup paths intended to be shared with this new task? Would a per-request minimum agreement floor (so every request meets 0.90) match the intended quality criterion before calibration?

---

## Note 2: FrontierRSI v1.2 Reciprocal Coordinate Asymmetry (`frontier_score.py`)

Target repository: `https://github.com/abundant-ai/frontier-rsi`

### Observed Behavior

In `frontier_score.py`, `maximize` tasks use cutoff `0.70 * anchor` and `minimize` tasks use cutoff `anchor / 0.70`, both linearly mapped to `[0, 150]`. For the exact same physical speedup ratio `x = T / T_0`, switching between latency (`minimize T`) and throughput (`maximize 1/T`) changes uncapped scores by `100 * (x - 1) * (7x - 10) / (3x)`.

Across all 2,016 trials in `frontier-rsi.org` v1.2, latency scoring adds up to +8.89 points on sub-anchor trials (matching `kernel-masked-attention`). Throughput scoring hits the 150 cap at `x = 20/23` (+15% speedup) versus `x = 11/14` (+27.3%) for latency (+450/23 = +19.57 max; +19.22 observed on `branch-sharing-generation`). Flipping `minimize` tasks to `1/T` swaps ranks 15 and 16 (`GLM 5.3` and `Kimi K3.1 Pro`).

A log-ratio formula `clip(100 * log(cutoff / raw) / log(cutoff / anchor), 0, 150)` gives the exact same score under `raw` and `1 / raw`. Is reciprocal coordinate invariance a design goal for future FrontierRSI scoring revisions?

---

## Note 3: Kumiko Runtime v5 Barrett FastDiv Range and SWAR Bias Generalization

Target repository: `https://github.com/Altena-Works/kumiko-runtime`

### Observed Arithmetic Properties

1. Barrett reciprocal range (`formal/PclqRtInvariants.lean`, Theorem 8): for `E = 32` and `d = 132` (`magic = 32,537,632`, `rem = 128`), `(u * magic) / 2^32` first overshoots `u / 132` at `u = 33,554,531`, over 63x below `2^31`. Using `E = 37` with `magic = 1,041,204,193` (`< 2^30`, `rem = 4`) is exact for all `0 <= u < 2^32` via `__umulhi(u, 1041204193) >> 5`.

2. Unified odd-lattice SWAR bias (`FITQ2`, `ZP4`, `NP4P1`): the three carry-free byte unpack biases (`0x7D` at 2-bit, `0x71` at 4-bit, `0x61` at 5-bit) all follow `bias(k) = 129 - 2^k` for `1 <= k <= 7`, covering 3-bit (`0x79`) and 6-bit (`0x41`) with zero inter-byte carry, and hitting an exact carry and INT8 boundary at `k = 8`.

Are any `krt` kernels invoking 32-bit Barrett division with divisors near 132 on indices that can exceed 33.5M?

> Automated posting by agentic team with human oversight.
