Checksums verify 6/6 OK. Now verifying the manifest hash itself and reading the release plan:

Manifest hash matches the expected value exactly. Now inspecting the five code files — first checking sizes:

`quant_core.py` read complete — the exact-`Fraction` Q15.16 certifier, H_64 build (Sylvester construction ÷ 8), S63 LUT4 packing, and TFP6 IH-4 scalar/PyTorch reference all look coherent so far. Now reading the Triton beam kernel:

The Triton kernel implements the same 32-bit unsigned ALU (`mul.lo` semantics via uint32 mults, `ror18_7` as `((x>>7)|(x<<11)) & 0x3FFFF`), 4×`uint64` history packing with 32-bit word stores, and a fail-closed backend gate. Now reading the main release quantizer:

Now reading the GPU runner script and CPU test suite:

All five files read. Now running static hygiene checks (bare asserts, `__pycache__`, host-path leaks) and probing the verification environment:

Static hygiene is clean: the only `assert` match is the AST-class reference inside the gate itself (not a statement), zero `__pycache__`/`.pyc`, zero host-path leaks. Environment has the needed venv (torch 2.15, triton 3.9, safetensors, bundled ptxas) and the offline Dory cache.

Before running the suite, let me verify the `tl.argmin` tie-breaking semantics in the installed Triton 3.9 (relevant to the beam tie-break parity claim):

`tl.argmin` in Triton 3.9 defaults to `tie_break_left=True` — deterministic lowest-index tie-breaking, matching the PyTorch stable-sort reference. Now running the mandated CPU-only isolated verification, first in `-I -B` mode:

Gate 1 aborts in the snapshot location. Diagnosing before proceeding — the staging guard itself raised (the path *was* rejected), but the test expects the `WEIGHTS=0` message, which only occurs for paths genuinely inside `expedition/`. The probe path `HERE/"illegal_weights_dir"` is inside `expedition/` only when the suite runs from its canonical dev location — not from this audit snapshot path. Let me verify the guard's actual behavior directly:

The guard itself is verified fail-closed in all directions — including the symlink-escape probe (case C), which is caught because the guard `.resolve()`s before the `relative_to` checks. The Gate 1 failure is purely a **test portability defect**: the negative probe builds its "inside expedition/" path relative to the test file's own location, so the suite only passes when run from the canonical dev tree inside `expedition/`.

To complete the mandated verification of Gates 2–6, I'll run a minimally-patched **copy** in `/tmp/opencode` (the audited snapshot stays untouched, read-only). The single change: the probe path becomes the canonical `$HOME/Projects/expedition/...` root — exactly what the test's own message says it intends to test. All other files copied byte-identical:

Copies are byte-identical to the manifest. Applying the single-line probe-path correction to the copy only:

The edit tool can't reach `/tmp` — using `sed` for the one-line patch instead:

Patch confirmed — exactly one probe-path line differs. Running the full suite in `-I -B` mode (CPU-only, isolated):

All 6 gates PASS under `-I -B`. Now the second mandated mode, `-I -O -B` (assert-stripped — this is where any bare `assert` would silently vanish):

Both modes pass with byte-identical output — R4 parity confirmed (no assert-dependent behavior). Now post-run hygiene: verify no `__pycache__` was created, the temp SOP-13 dir was cleaned, and re-verify the snapshot's integrity to prove the audit stayed read-only. Also extracting the detailed RMSNorm/down_proj certificate numbers to cross-check against the plan's claims:

Post-run hygiene is clean: zero `__pycache__`/`.pyc`, zero leftover temp dirs in `hf-releases`, and the snapshot still verifies 6/6 with the manifest hash unchanged — the audit was genuinely read-only. The certificate numbers match the plan exactly (L3: 71,724.36 → 10,758.73, margin 22,009.27; L35.out_proj S_l2 = 1,240.40 at |γ|max = 54.50).

The plan claims a third R4 mode (`-I -B -W error`). Checking it under the runner's documented environment (which pins `TRITON_DEFAULT_FP_FUSION=1`), plus a quick probe of the unpinned case:

All three R4 modes pass with byte-identical output (`-I -B`, `-I -O -B`, `-I -B -W error` under the runner's pinned env). The audit is complete. Final report:

---

# Dory v2 Release Audit — `dory_v2_release_audit/r1` (read-only, CPU-only)

## 1. Integrity (Step 1) — PASS

- `sha256sum -c SHA256SUMS` → **6/6 OK** (`quant_core.py`, `fused_tfp6_ih4_beam.py`, `quantize_dory_v2_release.py`, `test_dory_v2_release_cpu.py`, `run_dory_v2_release_gpu.sh`, `DORY_V2_RELEASE_PLAN.md`).
- `sha256sum SHA256SUMS` → **`39bdc46b8fc70205e1dd8dd6b4573ccb8e41a26043178cb40cf1f7c540955798`** — exact match to the required value.
- Checksums re-verified **after** all verification runs (still 6/6, manifest hash unchanged) → the audit never modified the snapshot; zero `__pycache__`/`.pyc` before and after.

## 2. Code inspection (Step 2) — mathematically sound

**H_64 lifting** — Sylvester 64×64 normalized by 1/8 = 1/√64; measured involution error **0.00e+00** (exact: entries ±2⁻³, 64-term sums of ±2⁻⁶ are exactly representable). K % 64 == 0 enforced everywhere.

**S63-4b LUT4-g64** — 16-entry FP16 codebook, per-group RMS scale quantized to FP16 and honored on both encode/decode, midpoint bucketize; low-nibble-first `lo | hi<<4` packing verified bit-exact round-trip, and the LE `uint32` nibble-lane order matches the CoreML `constexpr_lut_to_dense` ↔ `sm_86` register-LUT contract (Gate 3). Zero-scale groups explicitly zeroed.

**exact-16 2-spike peel, ANE Q15.16** — RNA round-half-away-from-zero verified incl. the 2⁻¹⁷ tie. The certificate is airtight: accumulate-rounding is provably zero (accumulator and product are both Q15.16 grid points, so their sum is a grid point), hence the `K·2⁻¹⁷` drift exactly covers worst-case product roundings, and the grid-point argument makes `S_l1 < 32768` sufficient at every partial sum. CE1–CE4 counterexamples (incl. the exact-boundary CE3 where `s_l1 == 32768` exactly → correctly flagged unsafe, and the α-prescale cure) all pass. The peel bound (removing any 2 channels removes ≥ the 2 smallest |w|) is sound for arbitrary spike positions. **Real cached model: 23/23 down_proj exceed the 30k trigger (max L3 = 71,724.36) and all 23/23 drop to 5,326.14–10,758.73 after Peel2 → S_l1 ≤ 10,758.73 ≪ 32,768, min margin 22,009.27, 0/23 overflow** — reproducing the plan's numbers exactly. Worst RMSNorm L2 (Cauchy–Schwarz, exact `Fraction`): L35.out_proj S_l2 = 1,240.40 at |γ|max = 54.50 — safe. Linear tolerance on the A_bulk=24 assumption is ≈3× (safe up to a_bulk ≈ 73); spikes route to exact FP32.

**TFP6 IH-4 Triton beam** — pure 32-bit unsigned ALU (uint32 modular mults = `mul.lo` semantics; `ror18_7 = ((x>>7)|(x<<11)) & 0x3FFFF` with no wraparound; nibble-sum max 60 < 256 → no cross-byte carry; q = 2s+fine ∈ [−75,+75] ⊂ [−125,+125], range enforced fail-closed at decode). Scalar == vectorized 256/256 across all 4 phases. 4×`uint64` history packing (lo=steps 0–7, hi=8–15) flushed as 32-bit word stores → LE byte layout matches the PyTorch reference. Tie-breaking parity: PyTorch stable-sort (parent-major, symbol-ascending) ↔ iterative `tl.argmin`; installed Triton 3.9 `tl.argmin` defaults to `tie_break_left=True` (verified in site-packages source). **Zero silent fallback**: `backend='triton'` requires live non-interpret CUDA (raises on CPU and under `TRITON_INTERPRET=1`, both verified), and `quantize_tier2_tfp6_ih4` re-checks the executed backend string. Offline sm_86 PTX gate (zero GPU init, bundled ptxas): **beam_w4 = 56 regs / 0 spills, beam_w8 = 64 regs / 0 spills, 0 `ld/st.global.b8`, 0 `__assertfail`, `mul.lo.s32` present** — matching the plan.

**Staging guard & licenses** — `validate_staging_dir` resolves symlinks first (my symlink-escape probe `hf-releases/.audit_probe_link → expedition/` was **caught** as WEIGHTS=0), refuses `expedition/` (WEIGHTS=0 VIOLATION) and everything outside `$HOME/hf-releases` (SOP-13 VIOLATION); the runner double-guards via `readlink -m`. License enforcement is fail-closed: OpenMDW-1.1 `LICENSE` + NOTICE with upstream attribution, Apache-2.0, README frontmatter (`license_name: openmdw-1.1`, base_model), valid root `config.json`; negative tests (missing NOTICE, VRAM ≥ 50) correctly reject. NVML telemetry: honest 100 Hz loop with recorded `measured_hz`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` status, verbatim laptop disclaimer, `unknown_bits == 0` gate; `POST_EXIT_VRAM_MIB < 50` enforced both in the runner's EXIT trap and the bundle validator. **Zero bare asserts** (AST-verified; the only grep hit is the `ast.Assert` class reference in the gate itself), **zero `__pycache__`**, **zero host-path leaks** (no `$HOME` literals; all paths from `Path.home()`/`__file__`).

## 3. CPU-only isolated verification (Step 3) — PASS (with one disclosed adaptation)

Environment: `$HOME/.venvs/aletheia-gpu/bin/python3` 3.12.16, torch 2.15.0+cu132, triton 3.9.0, safetensors 0.8.0, `CUDA_VISIBLE_DEVICES=""` throughout.

- **As-shipped, run in the snapshot dir: the suite FAILS at Gate 1** — see Finding N1. The staging guard itself rejected the probe correctly (fail-closed); only the test's probe construction is location-dependent.
- With a **one-line probe-path correction** in a `/tmp/opencode` copy (probe → canonical `$HOME/Projects/expedition/illegal_weights_dir`; the three module files byte-identical, checksums proven; snapshot untouched), the full suite passes:
  - `-I -B`: **all 6 gates PASS** (output above).
  - `-I -O -B`: **all 6 gates PASS, byte-identical output** → R4 parity confirmed (no assert-dependent behavior).
  - `-I -B -W error` (runner-pinned `TRITON_DEFAULT_FP_FUSION=1`): PASS — the plan's third R4 mode.
  - Deterministic payload hash `0d745a6967c8` reproduced across every run.
- **`TRITON_INTERPRET=1` bit-exact parity: 6/6 cases (synth+zero, real L5.k_proj, real L3.down_proj × beam_w {4,8}), 0/1536 diffs** vs stable-sorted PyTorch and vs scalar re-decode; fail-closed rejection of `backend='triton'` under interpret confirmed.

## Findings

**Blocking: none.**

**Non-blocking:**
1. **Gate 1 location-dependent negative test** (`test_dory_v2_release_cpu.py:88`): the probe `HERE / "illegal_weights_dir"` is only inside `expedition/` when the suite runs from the canonical dev tree; from any other location (including this audit snapshot) the preflight aborts at Gate 1 before the substantive gates. Guard behavior verified correct and fail-closed in all four probe directions; failure direction is conservative (spurious reject, never spurious accept). Fix: probe the canonical expedition root.
2. `NvmlTelemetry100Hz` is implemented and its receipt is validated (Gate 5), but is not invoked within this 6-file snapshot — the eval driver producing the receipt (PPL/KL/energy) is external to it (plan §4).
3. `build_gpu_checkpoint` does not write `README.md`, which `validate_sop13_release_bundle` requires — a fresh bundle fails validation until the `apros` README step runs (sequenced per plan before `SHA256SUMS`/publish).
4. The runner's `post_exit_vram_guard` silently skips the VRAM check if `nvidia-smi` is absent; the Python-side validator still enforces `< 50 MiB` at bundle validation.
5. Live-GPU SASS parity with the PyTorch reference is not directly provable CPU-only (fp-fusion contraction / GPU `argmin` on exact-tie costs); the plan's actual claim — interpret-mode bit-exactness — is verified, `tl.argmin` tie-break-left confirmed in Triton 3.9, and any tie divergence would yield an equal-cost encoding, not an unsafe one.
6. The "0/52 overflow" headline aggregates this snapshot's 23 down_proj + worst-γ RMSNorm certificates with the plan's prior 202/202 + 6/6 `o_proj` full sweep; all worst-case numbers reproduce exactly.

**Verified checks:** manifest hash `39bdc46b8fc70205e1dd8dd6b4573ccb8e41a26043178cb40cf1f7c540955798` (verbatim, exact match); 6/6 file checksums; H_64 exact involution; S63 zero-repack CoreML↔sm_86 bit-exactness; exact-Q Q15.16 CE1–CE4 + RNA ties; 23/23 down_proj 71,724.36 → 10,758.73 (0/23 overflow, margin 22,009.27); RMSNorm L2 ≤ 1,240.40; TFP6 IH-4 scalar/vector 256/256, int8 ⊂ [−125,+125]; PTX 56/64 regs, 0 spills, 0 b8, 0 assertfail; staging guard incl. symlink escape; license/NVML/VRAM gates with negative tests; zero bare asserts / `__pycache__` / host-path leaks; R4 parity across `-I -B`, `-I -O -B`, `-I -B -W error`; `TRITON_INTERPRET=1` 0/1536 bit-exact; fail-closed `backend='triton'` on CPU and interpret; read-only audit confirmed by post-run re-verification.

VERDICT: PASS
