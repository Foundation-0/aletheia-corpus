I'll begin the read-only audit. First, let me explore the snapshot directory and verify the checksums.

16/16 OK. Now let me verify the SHA256SUMS file's own hash:

Hash matches exactly. Now let me inspect `architecture_v3_1.py`. First, let me locate the key sections:

All key locations found. Let me read the core kernel-loading sections:

`_try_load_sibling_kernel` derives its module key from the actual filename (`_stage3_v31_ext_{stem}`) — never hardcoded. Let me check for any stale `_stage3_ext_` keys across the whole snapshot:

The only remaining `_stage3_ext_` references are in the findings doc (historical) and a regression guard in the test that asserts the stale key is absent. Now let me read `_dispatch_sibling_hd_kernel` and `chunk_householder_delta`:

The HD dispatch path is fail-closed. Now let me inspect the sparse-gather hook and the `StaticFCStaticDeepV3Decoder`:

The decoder pre-caches FP32 slopes and loads the fused kernels once at init. Now let me check the sibling kernel modules for their fail-closed backend enforcement:

Both sibling kernels have internal fail-closed guards. Let me look closer at the backend-decision logic in `fused_bf16_alibi_decode.py` and the HD backend tracking:

Backend semantics are clear so far. Let me verify the sparse-gather kernel's own backend attestation and check how the architecture validates it:

Let me read the sparse-gather entry point and its CPU/interpret handling:

Sparse-gather has no silent fallback — CPU-without-interpreter raises. Now let me complete the CUDA-Graph audit of the decoder (capture/step):

CUDA Graph capture is standard (warmup → capture → state restore, all preallocated buffers). Let me check one edge: `decode_attn_backend="triton"` with an FP64 model — is `eff_be="ref"` a silent fallback there?

The FP64→ref downgrade is honest (attested via `last_decode_attn_backend_used`, checked downstream by `kg_validator.py:420-424`), and CPU+FP32+triton still hard-raises inside the kernel. Now let me check for bare `assert`s and the `require` implementation:

Zero bare `assert`s. Let me confirm `require` raises unconditionally (safe under `python -O`):

`require` is a real raise (active under `-O`). Now let me inspect the test file, focusing on the bugfix regression coverage around lines 540-600:

Regression coverage for the HD dispatch fix is thorough (including the exact 'fallback' vs 'unknown' drift case, and strict triton_interpret rejection). Now let me check the test coverage for the `_alibi_slopes_f32` caching fix:

Direct regression coverage exists for the slope cache (FP32, contiguous, exact values). Let me read the full static-decoder test block:

Coverage is comprehensive. Let me quickly scan `pre_audit_cpu_gate.py` to confirm it's CPU-only, then run it:

The gate is CPU-only and RO-FS-safe. Let me check how it handles the G4 mtime check (no PASS_report file exists in this snapshot):

G4 is opt-in (`--require-g4`). Let me verify the verdict logic doesn't fail without it, then run the gate:

Missing G4 is handled gracefully (skipped → pass). Now let me run the CPU gate exactly as instructed:

Gate passes (2.45s, exit 0). G3 was skipped — let me exercise it too by passing `--sums`/`--prereg`, and confirm zero `__pycache__`:

Both gate runs pass with zero bytecode artifacts (and the directory is mounted read-only). Now let me check the main runner of `test_stage3_v3_1_cpu.py` and execute it:

The suite includes a PTX/interpreter gate that runs on CPU. Let me run the full test suite:

All gates pass, exit 0. Let me confirm the snapshot is still pristine (no bytecode artifacts, checksums still valid) and double-check the remaining audit items — silent fallbacks in the HD/sparse/decoder paths and the `verify` bypass check:

Snapshot remains pristine. The single `except Exception:` (line 188) is the triton-import probe in `check_hopper_triton_guard` which returns `False` → caller `require(ok_h, ...)` fails closed — not a silent fallback. Let me do a final sweep of all `backend='triton'` request sites and the HD attest consumer:

All triton request sites are fail-closed. Let me read the findings doc to cross-check the bugfix claims:

The findings doc matches the code exactly. As a final integrity check, let me confirm the R4 claim (safe under `python -O`, since `require` replaces asserts) with the `-O` variant:

`-O` variant passes identically. Final integrity re-check:

All checks complete. Here is the audit report:

---

# Blinded Read-Only Audit — `stage3_v3_1_audit/r3` (post-hotfix verification pass)

## 1. Snapshot Integrity — PASS

- `sha256sum -c SHA256SUMS` → **16/16 OK** (all files verified in-place).
- `sha256sum SHA256SUMS` → **`fcd91edef80d4f5c6f2f14d3283f23be1359667e71ef324578e63570a1c38480`** — exact match with the required digest.
- Directory is mounted read-only (`dr-xr-xr-x`, files `-r--r--r--`); re-verified **16/16 OK + 0 `__pycache__`/`.pyc`** after every run — the snapshot is byte-pristine post-audit.

## 2. `architecture_v3_1.py` Inspection — PASS

**Bugfix 1 — HD dispatch (stale `sys.modules` key eliminated):**
- `_try_load_sibling_kernel` (L207–225) derives its cache key from the actual filename (`_stage3_v31_ext_{stem}`) — structurally cannot go stale.
- `_dispatch_sibling_hd_kernel` (L384–422) loads the kernel and attests the *executed* backend via `get_last_hd_backend` fetched from the **same module instance** (single-source; `fn.__module__ == be.__module__` enforced by tests at L550/553). Unknown → `"python_fallback"` → rejected under `backend="triton"`.
- `chunk_householder_delta` (L425–485) is fail-closed at every branch: FP64 → `require(backend != "triton")` (L456); non-CUDA → L464; Hopper guard → L472; kernel unavailable → L480. Attestation requires exact `"triton_fused_hd"` — `triton_interpret` and `fallback` are strictly rejected (L411–421, tested at test L598–610).
- **Zero stale `_stage3_ext_` module keys**: grep across the snapshot finds it only in `V3_1_FINDINGS.md` (historical note) and in the test's *negative* source guard (L547).

**Bugfix 2 — FP32 slope caching in `StaticFCStaticDeepV3Decoder`:**
- `self._alibi_slopes_f32` built once in `__init__` (L2448–2452: FP32, `.contiguous()`), consumed at L2529 for non-FP64 dtypes → the kernel's defensive cast (`fused_bf16_alibi_decode.py:279`) never fires → **zero per-step casts/allocs inside the CUDA Graph**; scratch (`part_m/part_l/part_acc/out`) is fully preallocated (L2441–2444). Sibling loader fail-closed at construction (`require(self._fused_alibi_fn is not None)`, L2455); the kernel itself raises on `backend='triton'`-unavailable (L259–262).
- CUDA-Graph flow (L2554–2600): 3× warmup on side stream → capture → state restore; all static shapes; OOB slots poison to NaN; `_NoTF32` protects verification numerics; the test's `_SyncOpTracer` confirms **0/0/0 host syncs** per step.

**Sparse-gather hook (L1650–1684):** override/sibling loaded on CUDA only; executes with `promote_types` accum dtype, FP32/FP64 biases, contiguous tensors; `require(sparse_backend != "triton")` when unavailable (L1681–1684); the sibling module has *no* Python fallback at all (raises on CPU without interpreter, L352–353). Attestation `last_sparse_backend_used` is accurate.

**Bare asserts / silent fallbacks:** zero bare `assert` in all six files (grep + gate's AST scan `AST_asserts=0 (13 files)`); `require()` raises `RuntimeError` — active under `python -O` (confirmed by the identical `-O` run). The single `except Exception:` (L188) is the triton-version probe that makes the Hopper guard **fail closed**, not a swallow.

## 3. CPU Gate & Test Runs — PASS

- `pre_audit_cpu_gate.py` (isolated, no-GPU, `-I -B`): **PASS**, 2.45s ≤ 5s deadline, exit 0 — G1/G2/G5/G6/HopperGuard OK. With `--sums SHA256SUMS --prereg FC_NET_V3_1_PREREG.md`: additionally **G3=PASS** (prereg↔SHA bijection live).
- `test_stage3_v3_1_cpu.py`: **ALL G1..G6 + 47/47 KG mutations rejected + PTX gate + runner selftest PASS**, exit 0. Key regressions all green: `SiblingAttest=OK` (real `'fallback'` never `'unknown'`; CPU `backend='triton'` rejected on both FP64 and FP32; exact fail-closed message names the executed backend), Astra HD FP64 parity 8.88e-16 / GQA 3.33e-16, static decoder parity ≤4.00e-15, slope-cache check (FP32 + contiguous + exact `[0.0625, 0.015625, 0.0, 0.0]`), 0/0/0 syncs, 0 dead tensors.
- `python -I -O -B` re-run of the full suite: **bit-identical PASS** — R4-safety confirmed.
- **Zero `__pycache__`** after all runs (verified before and after each execution).

## 4. Non-Blocking Notes

1. **FP64 + `decode_attn_backend="triton"`** downgrades honestly to `ref` (L2528) instead of hard-raising like the HD path (L456). Deliberate (a BF16-read kernel cannot serve FP64 numerics), truthfully attested as `ref_alibi_decode`, and rejected downstream by `kg_validator.py:420–424` (covered by mutation tests at test L1227/L1297). CPU+FP32+triton still hard-raises inside the kernel. Design choice, not a hazard.
2. `_try_load_sibling_kernel` registers the module in `sys.modules` before `exec_module`; a failed exec would cache a partial module → subsequent loads return `None` → callers fail **closed** (safe direction only).
3. During CUDA-Graph *replay*, `last_decode_attn_backend_used` reflects capture-time execution (Python body not re-run) — telemetry nuance only; the replayed kernels are identical to those attested at capture.

---

Verified checks: 16/16 SHA OK · SHA256SUMS digest exact · stale `_stage3_ext_` key = 0 · HD/ALiBi/SG dispatch fail-closed = 6/6 sites · slope cache FP32+contiguous · 0 bare asserts · 0 silent fallbacks · 0 host syncs · 0 `__pycache__` · CPU gate PASS · full suite PASS (also under `-O`) · 47/47 KG mutations rejected.

VERDICT: PASS
