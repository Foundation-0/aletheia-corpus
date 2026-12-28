# Audit Flash — GPU_STRIKE6 Deliverable (independent, blinded, CPU-only)

Target: `deliverable/` (read-only). Env: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`. GPU untouched.

## 7-Gate Table

| # | Gate | Result | Evidence |
| --- | --- | --- | --- |
| 1 | Manifest & weight-free hygiene | PASS | `sha256sum -c` 75/75 OK (all files excl. SHA256SUMS); 0 weight/ELF/`__pycache__`/`.pyc`; 0 internal IDs (`GPU_STRIKE*`,`LPI-*`,`SOP-*`,`Track S*`,`EXP-Q*`,`AUDIT-*`,`CS-*`,`#45xx`); 0 `/home/`; 0 `ALETHEIA_*`; 0 org/agent/vendor names — incl. decompressed `.csv.gz` and `.mib` strings. Only public benchmark-target names (Qwen/Gemma/Dory) appear, as required. SHA256SUMS self-hash matches receipt. |
| 2 | CUDA C++ strict compile | PASS | `fit.cu`,`project.cu` → `nvcc -arch=sm_86 -std=c++17 -O3 -Xcompiler=-Wall,-Wextra,-Werror,-Wconversion -c`: exit 0, 0 stderr lines each. Grid dims use explicit `static_cast<unsigned int>`; all `size_t` math explicitly cast. `/tmp/audit_g6_*.o` deleted. |
| 3 | AST + bash -n + 3-mode replay | PASS | 0 bare `assert` (AST scan all `.py`); `bash -n` OK on `replay.sh`,`stage.sh`,`src/build.sh`; 3 modes `-I -B` / `-I -O -B` / `-I -B -W error` all exit 0, 0 stderr, byte-identical (same SHA-256 `84c1f95c…`). No `__pycache__` created. |
| 4 | Independent number reconciliation | PASS | 0 discrepancies. Every headline number recomputed from raw JSON/CSV with zero shared code (see below). |
| 5 | CodeQL / static security | PASS | subprocess list-form only (no `shell=True`); `TemporaryDirectory`/`mktemp -d`+trap; no `pickle`/`eval`/`exec`/`yaml.load`; 0 shadowed nested loop vars; 0 bare `except`; no implicit narrowing (proven by `-Wconversion -Werror` clean build). |
| 6 | apros gate | PASS | `verify_apros_gate.py --dupes --strict` on `README.md` and `RESULTS.md` (only 2 `.md`): both `0 failure(s), 0 warning(s)`. |
| 7 | SOP-27 why-peel T1–T4 | PASS | See `SOP27_WHY_PEEL_GPU_STRIKE6.md`. |

## Gate 4 spot-check detail (all recomputed from raw telemetry, 0 shared code)

- Qwen `v5`: PPL 8.4782, KL 0.03393, Top1 91.333, Top5 89.175, tok/s median 132.601 (n=5), tok/J median 1.9253, windows vs NF4 **7/8**. `v5_row`: 134.255 tok/s, 1.9892 tok/J, KL 0.05958. All match.
- Gemma `v5`: PPL 153.740, calibrated 55.775, KL 0.20184, Top1 83.032, windows vs NF4 **26/32**. All match.
- Logit-loss identity `ΔL = KL + E[(p−y)·Δl]` holds exactly: Qwen NF4−adaptive `+0.00708 −0.01612 = −0.00904` (= Δnll to 1e-6); Gemma NF4−v4 `+0.01144 −0.02850 = −0.01706` (= Δnll to 1e-6).
- Equilibrium (recomputed from raw `ids`+`tps`): Arm B strict **1.477×/1.469×, 3072/3072**; Arm B budget **1.863×/1.861×, 3072/3072**; Arm C budget **1.883×/1.878×, 3068/3072**; Arm C strict 1.140× (FAIL, as disclosed); Arm A **82.53→147.96**; all 18 per-seed speed rows (11/22/33) match; match fields independently re-derived from raw token `ids`.
- Dory: bridge table (identity/128/256/mlp) exact; live **fixed 384, cosine 266, margin 170, stress 36** /384; replay **cosine 380, margin 379, stress 368** /384 (recomputed from raw `ids`); perturbation **repair 0, kv 1, dynamic 10, both 10** flips/64 with KL `0 / 0.003609 / 0.105222 / 0.113454` — all exact.
- NVML 13 stages: Hz 100.06–122.22, peak ≤ 4195.19 MiB (≤4200), Live B = 0 (`cleanup_bytes`), Exit MiB = 2 (`.mib`), uncontrolled-laptop disclaimer present in every stage, all `success=true`.

## Blockers / Remediations

None. `R1..Rn`: none required.

## Notes (non-blocking observations)

- Public benchmark-target model names (Qwen2.5, Gemma 4, Dory 2.0) necessarily appear in README/RESULTS/source; no author-org, agent, or internal codenames leak.
- `probe-inputs` stage sampled at 122.22 Hz (short 0.68 s probe) vs ~100 Hz elsewhere — disclosed in receipt; within tolerance.
- Arm C strict (1.140×) and live Dory bridge are honest FAILs, correctly disclosed in the receipt; they do not block the PASS pillars.

VERDICT: PASS
