# Brief: `u2b-auditor-r4` — Swarm V Auditor (Zero-Shared-Code Oracle + GPU Receipt + Upstream PR Gate)

## Mission
Adversarially verify EVERY artifact produced in Swarm V (`@clifford-rns-gpu-eng`, `@upstream-buckmaster-patcher`, `@cyclotomic-ntt-theorist`).

## Verification Checklist
1. **R4 3-Mode Parity:** Run every CPU Python verification script under `-I -B`, `-I -O -B`, `-I -B -W error`, verify 0 bare `assert`s, deterministic SHA-256 outputs.
2. **Exact Algebraic Isomorphism & CRT Verification:** Independently confirm `Phi_r(a * b) == Phi_r(a) @ Phi_r(b) mod r` and `Phi_r^{-1}(Phi_r(a)) == a mod r` across ALL tested primes for `Z[i]`, `Z[w]`, `H_Hurw(Z)`, `Cl_{2,0}`, `Cl_{3,0}`, and `Cl_{0,6} ~= M_8(F_r)`, plus exact `int` CRT matrix-product parity!
3. **GPU Benchmark Audit (`K-06`):** Verify `bench_sm86_rns_tc.py` ran cleanly under `host_resource_guard.py --require-gpu-idle`, left `0 B` VRAM after teardown, tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, and achieved exact `0` max integer discrepancy between GPU INT8-TC output and exact CPU `int` reference!
4. **Upstream Patch Verification:** Confirm EVERY line number, symbol name, and diff in `upstream_patches/` matches our local `tristanbuckmaster/*` mirror verbatim, passes all tests, and contains ZERO `/home/` paths, ZERO internal codenames, and ZERO vendor/CLI names!
5. Write `$WORKDIR/UPSTREAM_AND_GPU_AUDIT_DOSSIER.md` with exact SHA-256 checksums, speedup tables, and crisp GO / HOLD verdicts for `Moissanite-Labs/kernels#127` and each of the 3 `tristanbuckmaster/*` upstream contributions.
