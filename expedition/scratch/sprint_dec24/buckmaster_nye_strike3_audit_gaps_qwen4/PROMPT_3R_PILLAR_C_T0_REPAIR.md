You are Surgical Repair Worker 3R (Aletheia Research, Laws 1-5, SOP-26).
Task: Patch Pillar C (Zimmermann ULP Gate) of Strike 3 (`AuditGapClosure.lean`, `verify_audit_gap_closure.py`, `verify_audit_gap_closure_independent.py`, `AUDIT_GAPS_CLOSURE_ANALYSIS.md`, `STRIKE3_RECEIPT.md`, `SHA256SUMS.txt`) so EVERY single ULP constant for glibc 2.44, CUDA 13.3.1, and LLVM 22.1.8 matches the RAW T0 Paul Zimmermann `glibc244.pdf` extracted in LPI-477 — ZERO secondary/swapped numbers!

Primary T0 truth sources:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/LPI477_HF_CERT_AND_GLIBC244_RECEIPT.md`
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.txt` (verify directly against the raw extracted PDF text!)
Target workspace to repair:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike3_audit_gaps_qwen4/`

EXACT INSTRUCTIONS:
1. Read `LPI477_HF_CERT_AND_GLIBC244_RECEIPT.md` Section 2 (all MISMATCH / OMITTED_FROM_T0 entries) AND double-check EVERY number directly in `zimmermann_glibc244/glibc244.txt`!
2. Inspect `AuditGapClosure.lean` around Pillar C (Zimmermann ULP Gate) AND check Pillar B's numbers against `LPI477_HF_CERT_AND_GLIBC244_RECEIPT.md` Section 1 (`alpha1/count/cells.json`, `block_options.json`, `elimination_order.json`).
3. Patch `AuditGapClosure.lean` cleanly (keeping `import Init` ONLY, 0 Mathlib, 0 sorry, 0 admit, 0 custom axioms, 0 `native_decide`) so that:
   - All 9 active `nsorbit` CUDA 13.3.1 fp64 functions use the EXACT raw T0 `glibc244.pdf` worst-case ULP values (e.g., `exp 0.928`, `log 0.564`, `sin 1.52`, `cos 1.52`, `tan 2.09`, `acos 1.53`, `atan2 1.77`, `pow 1.84`, `hypot 1.21` — verify EVERY one of the 9 directly in `glibc244.txt`!) and STILL strictly prove they clear the `3.1u`/`5.1u` budget! (Note: you can keep `nsorbit`'s observed `CUDA.md` empirical maxima in a SEPARATE clearly named table if helpful, NEVER conflated with Zimmermann's raw T0 `glibc244.pdf` worst-case column!)
   - CUDA 13.3.1 Bessel `j0/j1/y0/y1` use exact raw T0 values (`3.08e20`, `1.73e21`, `1.18e21`, `1.17e21`), and omit fabricated CUDA `pown`/`rootn` entries (or explicitly model `omittedFromT0` / move `pown`/`rootn` to glibc 2.44's exact `0.508`/`1.91`!).
   - `glibc 2.44` uses exact raw T0 values (`sinh 1.94e19` finite CORE-MATH integration hazard — NOT `Inf`! `j0 4.51e14`, `j1 4.47e14`, `y0 5.93e15`, `y1 5.56e15`, `pown 0.508`, `rootn 1.91`).
   - `LLVM 22.1.8` replaces the blanket `0.615` catch-all with the EXACT raw T0 `glibc244.pdf` per-function values (`0.500` for CORE-MATH-backed functions, `1.00` `atan`, `0.501` `atan2`, `0.613` `tanh`, `1.42` `cosh`, `Inf`/`-Inf` for `pow`, etc. — verify directly in `glibc244.txt`!).
4. Patch BOTH `verify_audit_gap_closure.py` and `verify_audit_gap_closure_independent.py` (maintaining 0 shared code, 0 bare asserts, 0 floats!) so they match the exact raw T0 `glibc244.pdf` table.
5. Re-verify `AuditGapClosure.lean` via the MANDATORY `K-06` `--pool lean` guard:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...`
   Run BOTH `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/strike3r_lean/AuditGapClosure.olean ...` AND `LEAN_PATH=/tmp/strike3r_lean [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh AuditGapClosure` -> MUST be `RC=0` with `0` warnings/sorry/custom axioms! Clean up `/tmp/strike3r_lean` after confirming.
6. Re-run R4 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH Python verifiers -> MUST be byte-identical `RC=0`, empty stderr!
7. Update `AUDIT_GAPS_CLOSURE_ANALYSIS.md`, `STRIKE3_RECEIPT.md` (keeping it `<=25` lines, explicitly noting the SOP-26 raw T0 `glibc244.pdf` repair!), and `SHA256SUMS.txt` (`sha256sum -c SHA256SUMS.txt` PASS), AND write a 10-line repair log `PILLAR_C_T0_REPAIR_RECEIPT.md` in that directory.
Do not modify git-tracked files outside the scratch directory.
