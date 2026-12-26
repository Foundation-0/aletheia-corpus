# `LPI-239` Tidepool v2.0 Build, Verification & Controlled Single-Change Ablation Pilot (Pure C++20 + AVX-512)

**STRICTLY PUBLIC WORKSPACE ONLY:**
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`.
- Do NOT read `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:private_org_ref]/`.
- `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (stage ALL binary checkpoints, logs, and replay traces strictly under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v20_pilot/`!).
- ZERO em dashes (`—`) anywhere in markdown reports or receipts.
- Wrap ALL compiled training/benchmark runs inside `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 600 -- <cmd>`.

## Baseline & Forensic Context (Read First)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_STAGE3B_V11_SURPRISE.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SPEC_LPI239_LOCKED_STAGE3_CONTRACT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` (`main.cpp`, `model.hpp`, `codecs.hpp`, `kernels_avx512.hpp`, `optimizer.hpp`, `pressure.hpp`, `experiment.hpp`, `checks.hpp`)

## Exact Tidepool v2.0 Upgrades to Implement (Modular Flags, Preserving 100% v1.1 Bitwise Parity!)
Keep the exact v1.1 behavior intact when `--v2` / individual flags are off so we can run exact controlled single-change ablations from a single compiled binary (`[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool`):

1. **Upgrade 1 (`G3` Rank-Collapse Cure — `--v2-rank`):**
   - Scale shared broadcast projections in the encoder (`model.hpp:118-128,185-197`) by `1 / sqrt(H)`: `(a . x) / sqrt(H)` and `(b . x) / sqrt(H)`.
   - Mix a fixed parameter-free signed lift `S(x)` into the gated hidden features: with `s(t) = t / sqrt(1 + t^2)`, set `h' = 0.625 + 0.25 * s(S x) + 0.25 * (h - 0.625)` where `S = I` for `H = 64` and `S = [I; normalized Walsh]` for `H = 128` (keeping `h' in [0.25, 1.0]`, exact `98,688` trainable scalar count!).
   - Verify initial & snapshot effective rank `>= 8` (target `> 20`), `max |corr| <= 0.995`, raw `peak/RMS <= 9.0001`.

2. **Upgrade 2 (`G1` Clock & Throughput Cure — `--v2-fast`):**
   - Hoist ONE packed weight transpose per weight update (cache the packed transposed view outside the example/scan backward loop instead of re-transposing per backward call in `kernels_avx512.hpp:45-51`!).
   - Vectorize the `2x2` spherical preconditioner, tangent projection, and retraction in `optimizer.hpp:45-86` with AVX-512 intrinsics, reuse scratch buffers, and fuse lane reductions in exact deterministic order!
   - Target: cut `(O + R + P) / F` from `34.96%` (`4.595 / 13.143 ms`) down to **`< 15%` (`< 1.97 ms`)** with bitwise-identical engineering replay!

3. **Upgrade 3 (`G2` + `G4` + `G5` Exact Tight-Frame `S^63` Readout — `--v2-fwht-bent`):**
   - Replace the rank-60 `GF(16)` `RS[4,2,3]` codebook (`max_ip = 1/4`, `peak/RMS = 4.0`, `1,024` indexed AVX-512 gather ops) with the exact **`RM(1,6)` + bent coset** tight frame on `S^63`:
     - The `256` unit codewords in `R^64` are `+- (1/8) w_u` and `+- (1/8) (bent * w_u)` for the `64` Walsh characters `w_u(x) = (-1)^{<u, x>}` (`u, x in {0,1}^6`) and the quadratic bent function `bent(x) = (-1)^{x_1 x_2 + x_3 x_4 + x_5 x_6}`!
     - Exact properties (verify in unit test across ALL `32,640` unordered pairs!): raw & centered rank = **`64/64`**, `C^T C = 4 I_64` (`cond = 1.0`), `peak/RMS = 1.0`, `max_ip = 1/8` (`min_chord = sqrt(7/4)`, `min_gap = 14` nats at `z = c_a`)!
     - Implement BOTH an exact scalar reference AND an **AVX-512 `O(d log d)` Fast Walsh-Hadamard kernel** (`FWHT(z)` and `FWHT(bent * z)` + sign-bit XOR -> `896` arithmetic instructions per 16 sites, ZERO indexed gathers!) and verify `< 1e-6` exact parity on all 64 basis vectors + random spheres!
     - Implement **bounded confidence gain** (`--v2-conf-gain`): `tau = 16.0 * s(||d||)` (`s(t) = t / sqrt(1 + t^2)`) from the final pre-scaled tangent proposal `d`, removing the `8 + log_2 cosh(2)` uniform-target CE floor while preserving the `<= 16` Lipschitz envelope (test BOTH fixed `16` and `tau = 16 s(||d||)` in the pilot!).

4. **Upgrade 4 (`G2` Supervision & Optimizer Wiring — `--v2-sup-opt`):**
   - Match distinct supervised text/image targets per wave (`225 -> 448` text, `24 -> 64` image) with clean logging of exact site counts, and support pure CE (`--ce-only`) vs CE + `0.25` cosine (`--ce-cos`).
   - Properly wire `eta = 0.025 * f(t) * m` and `beta2` into BOTH geometric moment factors and bias correction, supporting CLI flags `--lr-mult <m>` and `--beta2 <b2>` so we can run a quick controlled LR/`beta2` pilot (`m in {0.5, 1.0, 2.0}`, `beta2 in {0.95, 0.99, 0.999}`)!

5. **Upgrade 5 (`G6` Visual Nearest-Observed Residual Anchor — `--v2-vis-anchor`):**
   - For hidden `8x8` visual sites, initialize from the deterministic nearest observed Manhattan neighbor (fixed tie-break rule), preserve observed pixels identically (`0` drift), and predict `clip(v_near + delta, -1, 1)` with bounded circle-plane residual!
   - Verify held-out random-mask visual MSE beats the `0.018083` nearest-neighbor null (target `<= 0.98 * best_null`)!

6. **Upgrade 6 (`G5` Sharp Per-Site Competitor-Pair Certifier — `--v2-cert`):**
   - For any pair `(a, b)`, use the exact Cauchy-Schwarz constant `L_ab = 16 ||c_a - c_b||` (`16 sqrt(2)` for old max non-antipode; for `RM(1,6)+bent`, pairwise `L_ab in {8 sqrt(7), 16 sqrt(2), 24, 32}`, with exact antipodal redundancy when beating all non-antipodes!) and the numerically stable outward-rounded unit-sphere tie chord:
     `chord_ab = sqrt(2) * (g_ab / L_ab) / sqrt(1 + sqrt(1 - (g_ab / L_ab)^2))`
   - Track each site's conservative future motion tail (`b <- Q_i b + 2^{-18}` summed over remaining scans, FP margin `1 + 2^{-17}`), fail closed on ties or invalid gain lower bounds, and verify **`0` certified decode flips** across all windows!

7. **`G4` Native W4 G32 Parity Veto (UNCHANGED `56,832 B` PAYLOAD!):**
   - Keep exact `98,688` trainable scalars (`98,304` dense + `384` other) and exact `56,832 B` G32 W4 payload across every v2.0 configuration! Verify native W4 G32 parity checks pass `100%`.

## Execution Plan (Build -> Unit/Parity Tests -> Guarded 30s-Per-Arm Pilot!)
1. Implement all 6 modular upgrades cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/` and compile with `g++ -O3 -std=c++20 -march=native -mavx512f -pthread` (zero warnings `-Wall -Wextra`).
2. Run comprehensive unit & parity tests (`--self-test-v2`):
   - All `32,640` pairs of `RM(1,6)+bent` exact verification (`rank=64/64`, `C^T C = 4 I_64`, `max_ip = 1/8`, `peak/RMS = 1.0`).
   - Exact AVX-512 vs scalar FWHT parity (`max abs err < 1e-6`) + microbenchmark comparing old `RS[4,2,3]` gather vs `FWHT+bent` cycles/ns per 16 sites!
   - Exact v1.1 bitwise compatibility check + `G4` `56,832 B` W4 pack parity check + `G5` certifier `0` certified flips check!
3. Run a **fast guarded pilot (`30s` per arm**, seed `23901`, 4 threads, wrapped in `host_resource_guard.py --exec --min-mem-gib 12`, staging outputs under `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v20_pilot/`) comparing:
   - `P0`: `v1.1` baseline (exact parity anchor)
   - `P1`: `v1.1 + G1-fast + G3-rank` (measuring `(O+R+P)/F` drop and `eff_rank` jump!)
   - `P2`: `P1 + G2-sup-opt` (testing quick `LR` / `beta2` grid `m in {1.0, 2.0}`, `beta2 in {0.95, 0.99}` + CE-only vs CE+cos!)
   - `P3`: `P2 + FWHT-bent (fixed 16 vs conf-gain tau)`
   - `P4`: **Full Combined `v2.0`** (`G1 + G3 + G2 + FWHT-bent + G5-cert + G6-vis-anchor`) vs `AR` and `MDLM` at matched `30s` pilot wall budget (reporting `G1..G6` pilot numbers, sites/s, `(O+R+P)/F`, `eff_rank`, Wall 16-hole CE & acc, Cond BPB, W4 G32 BPB delta, certified exit rate & `0` flips, and Visual MSE vs `.01808` null)!

## Required Deliverables
1. Clean compiled `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` (`git diff --stat` clean, `WEIGHTS=0`).
2. Pilot report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI239_TIDEPOOL_V20_PILOT.md` (exact tables, SHA-256 of binary & pilot JSON receipt, honest gate-by-gate pass/fail & Go/No-Go recommendation for the full 220s/arm Stage-3B v2.0 locked benchmark; ZERO em dashes `—`).
3. Compact receipt (`<= 10` lines): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_TIDEPOOL_V20_PILOT.md`.
