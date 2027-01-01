# Worker: k128-auditor-r4 (Swarm AG — Adversarial Auditor for kernels#128)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi494_weft104_bayt43_kernels103_128/raw_t0/kernels_128_body.md` FIRST!

## Your Mission
1. Ruthlessly audit `@k128-exact-baselines`, `@k128-e2e-gpu-bench`, and `@k128-cost-selector` against EVERY requirement in `zero-aska`'s `kernels#128` spec:
   - Are the baselines genuinely the STRONGEST fair exact baselines (NOT strawman naive FP32 loops)?
   - Are encode, packing, transfer, GEMM, modular reduction, CRT reconstruction, and decode ALL included in cold vs reusable-packed measurements?
   - Are algebraic product-count ratio, CRT bit range, and actual measured throughput kept strictly distinct?
   - Is ordinary real arithmetic `R` included as an explicit negative control, with negative results reported honestly?
   - Are all outputs verified bit-exact (0 discrepancies) against an independent exact Python `int` oracle on signed inputs, cancellation tests, and overflow boundaries?
   - Did GPU measurements run under `host_resource_guard.py --require-gpu-idle`, record device/driver/warmup/repetitions/spread/clocks/power, verify `0 B` VRAM teardown, and avoid extrapolating from an uncontrolled laptop run?
2. Run R4 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on all CPU scripts, verify 0 bare `assert`s, verify `RECEIPT_K128_E2E.json` hashes, and check zero `/home/` paths, zero internal IDs, zero em dashes!
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_kernels128_algebraic_multiplier/AUDIT_RECEIPT_AG.md`!
