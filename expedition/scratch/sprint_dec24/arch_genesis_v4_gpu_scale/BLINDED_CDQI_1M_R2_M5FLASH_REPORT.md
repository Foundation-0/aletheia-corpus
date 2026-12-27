Audit complete. All files were read in full, and the cryptographic chain was verified computationally in-sandbox (pure-TypeScript SHA-256 over byte-faithful reads; no shell, no writes).

# Blinded technical audit — CDQI-1M falsification suite

## 0. Cryptographic seal (independently recomputed)

- All 13 digests in `SHA256SUMS` match the live bytes of every listed file, including `CDQI_1M_PREREG.md` (`8a9d1257…4215d07`).
- `sha256(SHA256SUMS)` = `5a620e3b20f138f389aa3f95a0aaeea5348f6640515152d57648df01e1022bec`, exactly equal to `SHA256SUMS_SEAL.txt`.
- The prereg's tail contains the exact 12-file G3 registry, and `SHA256SUMS` equals registry + prereg-digest line — precisely the construction enforced by `pre_audit_cdqi_1m.py:53-67` (`seal()`), cross-checked at launch by `run_cdqi_1m_gpu.sh:21` and `train_falsify_cdqi_1m.py:189-191`.

## 1. Parity, fairness, leakage

- **Parameter counts**: registry `cdqi_1m_protocol.py:12` = (963072, 963072, 963616, 963230, 963210, 962990); enforced per-arm at model construction (`cdqi_1m_models.py:304`) and in replay (`validate_cdqi_1m.py:270`). I verified all six counts analytically from the module tree — they match exactly.
- **Finding (disclosed, not hidden)**: parity is **not exact**. Max/min − 1 = 0.00065 (spread 626; 544 among primaries). This is explicitly preregistered (`CDQI_1M_PREREG.md:11-18`, tolerance ≤ 0.001) and enforced at `validate_cdqi_1m.py:250` and `pre_audit_cdqi_1m.py:136`. It deviates from "exact parity" but is compliant with the prereg's own decision rule.
- **Identical streams/optimizer/LR/tokens**: arm-independent RNG namespace `cdqi_1m_protocol.py:88-97`; every arm trains on `rows(seed, 128, "train", i)` (`train_falsify_cdqi_1m.py:60`); identical fused AdamW (0.9, 0.95), decay split, clip 1.0 (`train_falsify_cdqi_1m.py:42-50,71`); LR schedule `cdqi_1m_protocol.py:36-39` (64-step linear warmup, cosine to 10%), hash-pinned (`validate_cdqi_1m.py:36,275`); 3,145,728 tokens/arm (`cdqi_1m_protocol.py:18`); data hashes pinned (`validate_cdqi_1m.py:32-35,275`); seeds 370/371 in forward/reversed order (`train_falsify_cdqi_1m.py:208`); controls share all common init tensors via private generator (`cdqi_1m_models.py:292-303`, tested `test_cdqi_1m_cpu.py:429-434`).
- **Zero leakage**: causal masks `cdqi_1m_models.py:262` (CDQI, lag ≤ 0) and `:268` (others, lag < 0); conv4 front-pad-then-truncate is past-only (`:214-215`); delay taps past-only (`:45-52`); `exclusive_sum` (`:105-117`) is strictly exclusive and `csot` (`:120-128`) charges only key < write < query via `tril(start-1)`; targets never enter inputs (`cdqi_1m_protocol.py:82-84`); runtime exact-prefix oracle in FP64/BF16/BF16-autocast on trained weights (`cdqi_1m_models.py:318-337`, run at `train_falsify_cdqi_1m.py:140-144`, gate at `validate_cdqi_1m.py:293-295`).

## 2. Quantization / hardware math

- Q15.16: `LIMIT=32768`, `HALF=2^-17` (`cdqi_1m_eval_hardware.py:18-19`); exact rational L1/single/L2 proofs (`:50-61`); round-to-nearest-away natural-order replay `rna_excursions` (`:104-121`); 54.5√128 stress witness (`:135`); validator re-checks maxima/fail-count consistency and CDQI zero-fail (`validate_cdqi_1m.py:138-190`).
- INT8 sparse: directed nextafter boxes with envelope proof (`cdqi_1m_sparse.py:20-52`), margin 6.5 (`:16`), independent exact dyadic replay of every dot/bias/mask (`:87-123`).
- IH-4: verbatim TFP6 constants (`cdqi_ih4.py:18-22`), beam-4 quantization (`:185`, call site `cdqi_1m_eval_hardware.py:157-162`), int8 range require on decode (`cdqi_ih4.py:334+`). **Zero fallback**: non-pytorch backends fail closed (`cdqi_ih4.py:263`).
- W4-H64/W4A4: absmax/7, −7…7, H64 rotate (`cdqi_1m_eval_hardware.py:148-155`), input hook (`:165-178`).
- Telemetry: fail-closed NVML v2 only, no estimated power (`cdqi_1m_telemetry.py:16-35`); gap/range/finite rejection in `integrate` (`:37-60`); monitor errors propagate to main thread (`:63-100`).

## 3. Hardware identity & guardrails

- GPU identity: name + compute capability (8,6) + BF16 + NVML UUID match (`train_falsify_cdqi_1m.py:200-206`); format-rechecked in replay (`validate_cdqi_1m.py:241-244`).
- Memory ceiling: 4608 MiB allocator fraction (`train_falsify_cdqi_1m.py:207`); reserved ≤ 4608, peak < 5632, zero residual, < 50 MiB post-teardown and post-exit (`validate_cdqi_1m.py:255-257,289-292`).
- Launch interlock: exclusive device 0, G4 signed report, pinned guard SHA-256, preflight seal equality (`run_cdqi_1m_gpu.sh:11-23`); fail-closed finalization (`:28-34`; `validate_cdqi_1m.py:340-348` requires PENDING/unfinalized/matching run-id, exclusive-create output).

## 4. Asserts, bypasses, NaN/Inf

- **Zero bare `assert`** in all 8 `.py` files (full scan), additionally enforced by AST at seal time (`pre_audit_cdqi_1m.py:59-61`) and by `-O`/`-W error` differential runs with `cmp` (`verify_cpu.sh:15-31`).
- No `eval`/`exec`/`__import__`/swallowing `except` (the only regex hits were `model.eval()` method calls). No silent NaN/Inf coercion: JSON parse rejects NaN/Infinity/duplicate keys (`validate_cdqi_1m.py:41-54`), `allow_nan=False` (`cdqi_1m_protocol.py:29`), `error_if_nonfinite=True` clip (`train_falsify_cdqi_1m.py:71`), finite requires throughout.

## Observations (non-blocking)

1. Parity is tolerance-based (0.065% max spread), not exact — preregistered and enforced, but a deviation from an "exact parity" reading.
2. Prereg "Unit-ball q/k use epsilon 1/8" (`CDQI_1M_PREREG.md:20`) vs code `1/64` (`cdqi_1m_models.py:132`): consistent under the standard reading ε=1/8 with ε² inside `rsqrt`; applies identically to all three CDQI-family arms, so no fairness/leakage impact. Worth an author clarification.
3. `finalize` hardcodes `guard_rc=0` (`validate_cdqi_1m.py:348`); the true rc is gated in the shell (`run_cdqi_1m_gpu.sh:31`) — fail-closed overall.
4. G4 accepts only PASS-shaped reports (`pre_audit_cdqi_1m.py:75`) — by prereg design; KILL logic lives in the validator gates.
5. ANE per-row failure counts are bound by transcript hash but not independently recomputable from the artifact (maxima consistency is checked, `validate_cdqi_1m.py:175-179`) — inherent to the blinded design.

No blocking soundness, fairness, or leakage defect was found; the code matches its preregistration on every gate I could verify statically. Dynamic claims (training hashes, entropy gates, actual GPU behavior) are enforced fail-closed at runtime but were not executed here.

## Verdict

```text
CDQI-1M-v1
BLINDED: YES
VERDICT: PASS
SHA256SUMS: 5a620e3b20f138f389aa3f95a0aaeea5348f6640515152d57648df01e1022bec
```

Caveat attached to the PASS: item 1 above — if "exact parameter budget parity" is interpreted literally rather than per the preregistered ≤0.1% tolerance, the suite does not meet it (max spread 626 params, `cdqi_1m_protocol.py:12`), though this is fully disclosed in `CDQI_1M_PREREG.md:11-18` and enforced in code.