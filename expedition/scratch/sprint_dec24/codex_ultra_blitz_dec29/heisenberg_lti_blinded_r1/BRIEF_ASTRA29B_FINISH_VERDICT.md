# Blinded Audit Wrap-Up: Exact-Rational 2D Heisenberg LTI Certificates (Final Verdict & Literature Check)

**Context:** You are completing an independent blinded mathematical review of the read-only snapshot at:
`$HOME/.cache/aletheia-snaps/heisenberg_lti_blinded_r1/`
in working directory:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/heisenberg_lti_blinded_r1/`

Almost all numerical and independent-verifier work from the previous turn is ALREADY COMPLETED on disk:
- `independent_heisenberg_recheck.py` (zero-shared-code pure-stdlib verifier): `PASS 14 lower, 6 upper` across all 3 R4 invocations (`independent.base.log`, `independent.opt.log`, `independent.warn.log` — byte-identical SHA-256 `f712002cac2e31399c5b0df4f294895b09dbfd9cbc5bcaa516b04bbb773c1dbf`).
- Candidate verifier `verify_heisenberg_lti.py`: `3× R4` byte-identical (`6c866004d53fac57e95d11acad651705bd2e6c7af3e4b98b816025ffff7d1e52`), mutations (`242/242` exit 0), torus check (`exit=0`).
- `arithmetic_probes.log` already documented five boundary-condition gaps in `verify_heisenberg_lti.py` (signed 64-bit packed-slot overflow on out-of-range integer coefficients, repeated JSON keys, boolean entries in integer permutation arrays, unknown extra coupling keys, and missing `lx > 0 and ly > 0` check on `lx * ly`), while confirming that all 20 supplied certificates lie far below the 64-bit packing bound and are mathematically valid under `independent_heisenberg_recheck.py`.
- `candidate_hardening.patch` was drafted, and `guard_test.log` showed 2 hunks had line-number offsets against `verify_heisenberg_lti.py`.

## Remaining Tasks (Finish Cleanly & Write Final Verdict)

1. **Complete the Prior-Art & Novelty (`N0`/`N1`) Check (Read-Only Web/API):**
   - Finish querying Zenodo, arXiv, and DataCite (with clean short queries so they do not time out) specifically for any 2024–2026 certified/exact or floating-point thermodynamic-limit lower bounds for:
     - **2D Square $J_1$–$J_2$ Spin-1/2 Heisenberg Antiferromagnet** at $J_2 \in \{0.25, 0.5, 0.55, 0.6, 1.0\}$ (verify Wang et al. PRX 2024 values AND check whether any 2025–2026 Zenodo/arXiv paper published tighter or exact-rational thermodynamic-limit bounds for square $J_1$–$J_2$).
     - **2D Triangular-Lattice Spin-1/2 Heisenberg Antiferromagnet**: inspect Zenodo `25643657` (`-0.5967`?) and `25526038` and the candidate's own `PRIOR_ART_HEISENBERG_LTI.md` to confirm the exact normalization ($S=\sigma/2$ vs $\sigma$, per-site vs per-bond) and whether the candidate's `-0.58359` is `N0` (and why) or `N1`.
     - **2D Kagome & Square $J_2=0$ & 1D Chain**: confirm exact normalization against Zenodo `25721159`, `25262294`, `25025685`, `24618645`, `25586773`, `25526038`.
   - Record every checked source, DOI/URL, normalization convention, and bound value in `literature_verification_complete.md`.

2. **Produce a Clean, Zero-Reject Unified Patch (`candidate_hardening_v2.patch`):**
   - Generate a clean `diff -u` patch against `$HOME/.cache/aletheia-snaps/heisenberg_lti_blinded_r1/verify_heisenberg_lti.py` fixing ALL five input/arithmetic boundary conditions:
     1. Exact packed-slot overflow guard (`sum(abs(v) for v in table.values()) < (1 << (SLOT - 1))` — or better yet, exact arbitrary-precision / overflow-proof check on every bucket sum before bit-packing, including `ident_coeff` and `denom * e_cell` if relevant! Verify no possible intermediate addition before unpacking can wrap or bleed across `SLOT` bits!).
     2. Strict JSON duplicate-key rejection (`object_pairs_hook=unique_fields`).
     3. Strict exact-key-set checks on lower/upper certificates and couplings (`set(cert) == ...`, `set(couplings) == ...`).
     4. Strict `is_int` (rejecting `bool`) on all permutation indices and numeric fields.
     5. Strict `lx > 0 and ly > 0` on upper-bound tiles (so `lx=-4, ly=-4` cannot pass `1 <= lx*ly <= 16`).
   - Test applying `candidate_hardening_v2.patch` cleanly (`0` rejects, `0` fuzz) to a fresh copy in `$PWD/patched_verify_test/verify_heisenberg_lti.py`, and confirm:
     - All 20 certificates in the snapshot PASS `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).
     - All 5 synthetic mathematical edge-case inputs (`wide_indefinite`, `repeated_key`, `boolean_permutation`, `unknown_coupling`, `negative_tile`) are cleanly REJECTED with exit code 1.
   - Note: Keep all variable names, comments, and prose strictly mathematical (e.g., "boundary-condition edge case", "signed-slot overflow guard", "schema validation") — zero security/exploit jargon.

3. **Write Final Formal Verdict: `BLINDED_AUDIT_VERDICT.md`:**
   - Must contain:
     - **Overall Verdict** (clearly distinguishing: (a) **Mathematical validity of the 20 certificates**: PASS/FAIL via `independent_heisenberg_recheck.py` `3× R4`, (b) **Verifier soundness before hardening**: FAIL / PASS_WITH_REQUIRED_HARDENING due to the `SLOT=64` overflow + schema edge cases, (c) **Novelty (`N0`/`N1`) verdict per lattice/coupling** after live 2026-12-30 literature verification).
     - **Numbered Findings Table (`F1`, `F2`, ...)** with severity (`BLOCKER`, `MODERATE`, `MINOR`), exact file/line reference, mathematical proof/witness, and exact required fix (`candidate_hardening_v2.patch`).
     - **Independent Re-Verification Table** listing all 20 certificates, exact fractions, decimal values, and `independent_heisenberg_recheck.py` status + `3× R4` SHA-256.
     - **Prior-Art & Novelty Audit Table** comparing each claimed `N1` and `N0` bound against live-verified literature with exact Hamiltonian conventions.
     - **Ship Readiness Checklist**: exact conditions required before merging into `Foundation-0/physics0` (specifically applying `candidate_hardening_v2.patch`, bundling `independent_heisenberg_recheck.py`, updating `PRIOR_ART_HEISENBERG_LTI.md` with any newly located 2026 Zenodo records, and re-running `3× R4` + expanded mutation suite covering the 5 new guards).
   - Keep `BLINDED_AUDIT_VERDICT.md` completely blind (zero model/CLI/vendor names, zero internal workflow IDs).
