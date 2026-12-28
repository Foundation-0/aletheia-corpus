# Blinded Verification Audit — GPU_STRIKE3 Fast LUT-4 v2 & Real-LLM

**Auditor role:** independent blinded verifier. **Mode:** CPU-only (`CUDA_VISIBLE_DEVICES=""`); no GPU execution invoked. **Scope:** every script, `src/` C++/CUDA/Python, `deliverable/`, `GPU_STRIKE3_RECEIPT.md`, `methods.md`, `results/*.json|csv`, `deliverable/SHA256SUMS`. No existing source file was modified; only this file and `SOP27_WHY_PEEL_GPU_STRIKE3.md` were written.

Package: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike3_fast_lut4_v2_and_real_llm`

---

## Gate 1 — Privacy, Host Paths, Internal IDs, Env Vars & Weight Hygiene

**WEIGHTS=0: CONFIRMED.** Zero `.safetensors` / `.bin` / `.pt` / `.pth` / `.gguf` / `.ckpt` blobs anywhere in the tree. Zero ELF/objects inside `deliverable/`.

**`deliverable/` markdown is clean.** `deliverable/README.md` and `deliverable/BENCHMARK.md` contain no model/vendor names, no `/home/` paths, no internal IDs — they refer to "the smaller one" / "the larger checkpoint". `methods.md` is likewise anonymized (template placeholders, no model names).

**Must-scrub hits inside `deliverable/` (internal env-var names) — exact `file:line`:**

| file:line | hit |
| --- | --- |
| `deliverable/src/decoder.py:203` | `root=Path(os.environ['SMALL_CACHE'])` |
| `deliverable/src/states.py:119` | `root=Path(os.environ['SMALL_CACHE'])` |
| `deliverable/src/audit.py:73` | `root=Path(os.environ['LARGE_CACHE'])` |

These are internal host-config env-var names. Low severity in isolation (opaque names, no values/paths leak in `deliverable/` alone), but they should be renamed to generic, documented variables (e.g. `SMALL_CKPT_DIR` / `LARGE_CKPT_DIR`) or removed before a public PR.

**Gap in the package's own gate:** `verify.py`'s leak regex does **not** include `SMALL_CACHE`, `LARGE_CACHE`, or `ALETHEIA_*`; it passes (`source and package checks passed`) despite the three hits above. The regex should be extended.

**Working-tree files that contain internals and must NOT ship (they are outside `deliverable/`):**
- `GPU_STRIKE3_RECEIPT.md:1` (`GPU_STRIKE3`, `RTX 3080 Laptop SM 86`), `:36` (`Qwen2.5-1.5B-Instruct`), `:49` (`Dory-2.0-4B`).
- `guard.sh` (HF cache paths `models--Qwen--...`, `models--nvidia--...`; `$HOME/.venvs/aletheia-gpu`, `$HOME/.gemini/.../aletheia-research`, `ALETHEIA_RESOURCE_GUARD_ACTIVE`), `runner.py` (`ALETHEIA_RESOURCE_GUARD_ACTIVE`, `3080 Laptop`), `supervisor.py` (`ALETHEIA_RESOURCE_GUARD_ACTIVE`), `finalize.sh` (`[REDACTED_SECRET:unix_home_path]/...`, `$HOME/.venvs/aletheia-gpu`), `receipt.py`, `assemble.py`, `verify.py`, `PROMPT_GPU_STRIKE3_*.md`, `PROMPT_FLASH_AUDIT_GPU_STRIKE3.md` (all contain `[REDACTED_SECRET:unix_home_path]`, `sprint_dec24`, `GPU_STRIKE`, model names).

**Gate 1 result: PASS with 3 scrub items** (the env-var names in `deliverable/src/`). Everything else leaking internals lives outside `deliverable/` and is excluded from the ship set.

---

## Gate 2 — Raw Data vs. Claim Reconciliation (Zero Fabrication)

Independent read-only parse (`python3 -I -B`) of every `results/*.json` / `*.csv`, cross-checked against every table number in `GPU_STRIKE3_RECEIPT.md` and `deliverable/BENCHMARK.md`.

**Result: 306 / 306 checks matched.** No discrepancy > 1e-4 (the large majority match to ≤1e-6). Zero fabrication detected.

Coverage highlights (all reconciled to raw artifacts):
- **Projections:** B1 GB/s / B1 × / B4 × spans and per-shape first-loss `B*` for all 10 path/cache rows across the 5 shapes; selection geomeans `A=1.02188`, `B=1.02640` (receipt rounds to `1.0219/1.0264`); targets `220 GB/s B1 = 2/5`, `1.15× B4 = 2/5`; worst FP64 relative `L2 = 5.1948e-07`, `linf = 8.772e-07`; CUPTI denied code `35`.
- **Parity count note:** receipt says "320 packed cases." Raw grids carry `bitdiff` on 640 rows, but that is 320 *distinct* parity evaluations (4 methods × 16 batches × 5 shapes) denormalized onto hot+flush row pairs that share one measurement. The receipt's "320" is correct; all `bitdiff==0`.
- **Qwen2.5-1.5B quality:** FP16 / LUT-4 v2 / NF4 / RTN-INT4 PPL, KL, Top-1, Top-5 all match (`ppl == exp(nll)` verified); dense `2944.40` MiB and packed `1109.20` MiB match `weight_bytes/2^20`.
- **Decode:** eager/graph `t/s`, `mJ/t`, `t/J` for all four arms at B1/128; eager `t/s × 0.808/0.804/0.881/0.925` and graph `× 1.361/1.330/0.960/0.958`; eager lost `4/4`; Design A beat B in all four graph cases incl. B1/128 `132.928 t/s`, `2.294 t/J` (B: `116.45`, `1.739`); profile `proj 10.03 / attention 4.12 / head 1.37 / other 3.60 ms`; KV `5.25 MiB`.
- **Dory-2.0-4B:** 65 matrices; adaptive wins `64/65`; family `all` means for adaptive/v3/nf4/uniform (W, Y, cosine) recomputed independently and match; the single adapter-gate exception (`NF4 0.085495` vs `adaptive 0.087539`) confirmed.
- **ClockGate:** oracle `0/512, 0%`; calibrated `0/512, 0%`; residual `5/512, 0.104632%`; entropy `8/512, 3.515625%` — all match `clock.json`.
- **TRIAD-GAUGE:** `PR=2.776` (recomputed from spectrum), `r99=894`, `d=1536`; full N=16…1536 Top-1/Top-5 curve; self/shared `640/640`, raw `4/19`, shuffle `6/31` — all match `gauge.json`.
- **Stage table:** all 13 stages' `s`, `W`, `Wh`, peak MiB, exit MiB match `*.stage.json` / `*.exit`.

**Gate 2 result: PASS (306/306).**

---

## Gate 3 — Manifest & SHA-256 Integrity

`sha256sum -c deliverable/SHA256SUMS`: **84 / 84 OK**, zero failures. The receipt's embedded manifest SHA-256 (`d566c626…`) is the checksum of `deliverable/SHA256SUMS` itself.

**Gate 3 result: PASS (84/84).**

---

## Gate 4 — Zero Bare `assert` & Python R4 Hygiene

- AST scan (`ast.Assert`) over **all** `.py` files (excluding `build/`): **0 bare `assert` statements.**
- CPU verifier `src/replay.py` run under all three interpreter modes, exit `0` each:
  - `python3 -I -B src/replay.py` → exit 0
  - `python3 -I -O -B src/replay.py` → exit 0
  - `python3 -I -B -W error src/replay.py` → exit 0 (no `ResourceWarning`; file handles are context-managed or explicitly closed)
- Package self-gate `verify.py` → exit 0 (`source and package checks passed`).

**Gate 4 result: PASS.**

---

## Gate 5 — Honest Falsification & Scope Accounting (Law 4)

Every negative / partial result is reported prominently, without spin. Verified present at the cited locations:

| Claim | Where reported |
| --- | --- |
| Universal `220 GB/s B1` met only `2/5`; `1.15× B4` only `2/5` | `BENCHMARK.md:24`, `RECEIPT:34` |
| Eager decode lost `4/4` (`0.808/0.804/0.881/0.925`); graph won B=1 (`1.361/1.330`) and lost B=4 (`0.960/0.958`) | `RECEIPT:45–46`, `BENCHMARK.md:65` |
| `NF4` beat `LUT-4` on raw PPL (`8.643` vs `8.721`) while `LUT-4` beat `NF4` on KL (`0.0664` vs `0.0735`), Top-1 (`89.21` vs `87.65`), Top-5 (`86.58` vs `85.33`) | `RECEIPT:41–42,46` |
| Dory fidelity used embedding-derived activation proxies; explicit "No recurrent forward claim" | `RECEIPT:56`, `BENCHMARK.md:144`, `blueprint.json:2803` ("Surrogate second moments only") |
| `ClockGate` saved `0%` on real model (oracle/calibrated `0/512`); only residual `0.105%` / entropy `3.52%` | `RECEIPT:58`, `BENCHMARK.md:152–153` |
| `TRIAD-GAUGE` low `PR=2.776` "did not predict exact recovery" (`N*=1024`, `r99=894`) | `RECEIPT:59,64` |
| NVML board-power disclaimer (excludes CPU/RAM) | `RECEIPT:2`, `BENCHMARK.md:190`, `README.md:20` |
| First sweep stalled on partial warp; discarded and rerun | `RECEIPT` preamble, `methods.md` |
| A/B aggregate difference "under half a percent… one sweep cannot resolve a stable advantage" | `BENCHMARK.md` projection-grid preamble |

**Gate 5 result: PASS.** Scope limits (proxy inputs, no recurrent claim, board-only power, unresolved 512–1024 interval) are stated, not hidden.

---

## Gate 6 — Proactive CodeQL Security & Compiler Audit (C++/CUDA)

Files inspected: `src/project.cu`, `src/fit.cu`, `src/ordered.cpp`, `src/stalls.cpp` (identical copies under `deliverable/src/`).

**Clean (no action):**
- No `cudaMalloc` / `cudaMemcpy` / `cudaFree` / `cudaMemset` — all device memory is caller/PyTorch-managed and passed as raw pointers; nothing to check at this layer.
- No `printf`/`sprintf`/`snprintf`/format-string usage.
- No `popen`/`system`/`exec*`/shell invocation — no injection surface.
- **No 32-bit × 32-bit overflow pattern.** All dimension arithmetic (`n*k`, `row*stride`, `b*a.k`, `group*64`, `plane+b*(a.k/4)+i*stride+j`) is carried in `sz = std::size_t` (64-bit) from the operand up, so products are 64-bit throughout. Shift amounts (`16*(i&1)`, `8*(i%4)`, `4*h`) are bounded small. This is the correct pattern and avoids the classic widening bug.

**Flagged — four `size_t → unsigned/int` narrowing conversions at API boundaries** (identical line numbers in `src/` and `deliverable/src/`). All are bounded by the entry guards (`n,k ≤ 65536`, `b ≤ 16`, `k%64==0`) so they are **safe in practice**, but CodeQL (`cpp/integer-overflow`, narrowing) will flag them; add explicit casts before PR:

| file:line | code | narrowing | bound under guard |
| --- | --- | --- | --- |
| `src/project.cu:171` (=`deliverable/src/project.cu:171`) | `const unsigned grid=(a.n+3)/4;` | `size_t→unsigned` | ≤ 16384 |
| `src/project.cu:176` (=`deliverable:176`) | `dim3((a.k+255)/256, b)` | `size_t→unsigned` | ≤ 257 |
| `src/project.cu:199–201` (=`deliverable:199`) | `cublasGemmEx(…, a.n, b, a.k, …)` | `size_t→int` (cuBLAS params are `int`) | ≤ 65536 / 16 |
| `src/fit.cu:98` (=`deliverable/src/fit.cu:98`) | `encode<<<(groups+3)/4, …>` | `size_t→unsigned` grid dim | ≤ ~16.8M (< 2³¹) |

**Remediation:** wrap each in `static_cast<unsigned>` / `static_cast<int>` immediately after the existing guard (or add a `static_assert` on the bound). No bounds-check, format-string, or injection defects found.

**Gate 6 result: PASS with 4 hardening items** (narrowing casts; none exploitable given guards).

---

## Gate 7 — External Prose Gate (`apros`)

`python3 -I -B scripts/verify_apros_gate.py <file> --dupes --strict`:

| file | result |
| --- | --- |
| `deliverable/README.md` | PASS — `0 failure(s), 0 warning(s)` |
| `deliverable/BENCHMARK.md` | PASS — `0 failure(s), 0 warning(s)` |

**Gate 7 result: PASS (2/2).**

---

## VERDICT: CONDITIONAL_PASS

The package is scientifically honest and numerically sound: **306/306** claim-to-data reconciliations match, **84/84** checksums verify, **0** bare asserts, the CPU verifier passes in all three interpreter modes, every negative result is reported without spin, and both deliverable prose documents pass the external prose gate. No fabrication, no weight leakage, no injection/format-string defects, and no 32-bit overflow pattern in the kernels.

It is **conditional** rather than clean because of a small, fixed set of pre-PR remediation items (none affect the measurements):

### PR-remediation checklist for `Moissanite-Labs/kernels`
1. **Scrub internal env-var names in `deliverable/src/`** (Gate 1):
   - `deliverable/src/decoder.py:203` — rename `SMALL_CACHE`
   - `deliverable/src/states.py:119` — rename `SMALL_CACHE`
   - `deliverable/src/audit.py:73` — rename `LARGE_CACHE`
   - Use generic documented names (e.g. `SMALL_CKPT_DIR` / `LARGE_CKPT_DIR`) or drop the device-only path resolution from the shipped source.
2. **Extend `verify.py`'s leak regex** to include `SMALL_CACHE`, `LARGE_CACHE`, `ALETHEIA_` so the package's own gate catches these (currently passes over them).
3. **Add explicit narrowing casts** (Gate 6) at `project.cu:171`, `project.cu:176`, `project.cu:199–201`, `fit.cu:98` (`static_cast<unsigned>` / `static_cast<int>` after the existing guards) to satisfy CodeQL.
4. **Confirm ship set excludes working-tree files** that carry internals: `GPU_STRIKE3_RECEIPT.md`, `methods.md` (clean, but confirm), `guard.sh`, `runner.py`, `supervisor.py`, `finalize.sh`, `receipt.py`, `assemble.py`, `verify.py`, `PROMPT_*.md`, `logs/`, `build/`. Only `deliverable/` should ship.
5. **Re-run** `deliverable/reproduce_cpu.sh` and `sha256sum -c deliverable/SHA256SUMS` after any scrub edit, and regenerate `SHA256SUMS` if any shipped file changes.

Items 1–3 are small, local, and do not touch any measured number. Once applied and the manifest is regenerated, this package is ready for the public org PR.
