ALETHEIA-SCOPE: pure-lean

# Continuation Wrap-Up: Finalize Exact-Rational Thermodynamic-Limit Lower Bound Certificates for 2D Frustrated Spin-1/2 Heisenberg Antiferromagnets

Your prior session in this workspace (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus25_quantum_heisenberg_lti/`) already solved the hard cluster relaxations, wrote `verify_heisenberg_lti.py` (35.5 KB) and `mutate_heisenberg_lti.py` (18 KB), wrote `/tmp/heis_work/PRIOR_ART_HEISENBERG_LTI.md`, and generated 15 JSON certificates (12 of which already PASS `verify_heisenberg_lti.py` in ~10 seconds), before hitting the 45-minute wall clock while finishing the 16-site square $J_1$–$J_2$ (`b16`) certificates and the final report.

**CRITICAL RESOURCE CONSTRAINT (STRICTLY CPU-ONLY, ZERO NEW HEAVY SOLVERS):**
- Do **NOT** launch any new heavy `bun3.py` / multi-minute numerical optimization sweeps! All needed `sol_*.npy` vectors are ALREADY computed and saved in `/tmp/heis_work/`.
- Use standard system `python3 -I -B` for pure-stdlib exact rational verification (`int`/`fractions.Fraction`, zero floats in any proof-checking path). If you need numpy/scipy solely to round existing `/tmp/heis_work/sol_*.npy` into rational JSON certificates (strictly outside the verifier!), use the existing virtualenv `/tmp/heis_work/v/bin/python` sequentially on 1 CPU core (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`).

## Required Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus25_quantum_heisenberg_lti/`

1. **Fix & Complete All `b16` Square $J_1$–$J_2$ Certificates from Saved `/tmp/heis_work/sol_*.npy`:**
   - Currently `verify_heisenberg_lti.py` outputs `PASS` on 12 certificates (`chain_J2_0p0_13site`, `chain_J2_0p0_aux_8site`, `chain_J2_0p5_majumdar_ghosh_3site`, `kagome_aux_star12`, `kagome_k14`, `triangular_t14`, `square_J2_0p5_aux_diamond13_6spin`, and all five `square_J2_*_upper_tile4x4`), and `FAIL: block not positive` on `square_J2_0p0_b16.json`, `square_J2_0p25_b16.json`, `square_J2_0p5_b16.json`.
   - Inspect why those 3 `b16` JSONs failed positivity (likely rational rounding slack or Cholesky padding in `/tmp/heis_work/mkcert.py` / `fix*.py`), fix the rational rounding margin cleanly (keeping exact thermodynamic-limit soundness — every block strictly PSD with exact integer/rational certificate!), and generate passing `b16` JSON certificates for every solved $J_2$ value in `/tmp/heis_work/` (`0.0`, `0.25`, `0.5`, and `0.55`, `0.6`, `1.0` if saved `.npy` files exist — check `ls /tmp/heis_work/sol_square_b16*`).
   - Verify that **100% of JSON files in `certificates/` PASS** `verify_heisenberg_lti.py` with exit code `0` (remove or replace any stale failing JSON so zero failing files remain in `certificates/`).
   - Also check if any `kagome_k15s` or tighter `kagome_k14` / `triangular_t14` `.npy` already saved in `/tmp/heis_work/` produces an even tighter passing certificate in under 2 minutes of pure rounding (optional — only if already solved and fast!).

2. **Copy & Verify Prior-Art Survey (`PRIOR_ART_HEISENBERG_LTI.md`):**
   - Move/copy `/tmp/heis_work/PRIOR_ART_HEISENBERG_LTI.md` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus25_quantum_heisenberg_lti/PRIOR_ART_HEISENBERG_LTI.md`.
   - Double-check every cited published lower bound and variational/DMRG/QMC reference value (Anderson 1951, Tarrataca, Barthel–Hübener 2012, Baumgratz–Plenio 2012, Kull–Schuch–Bény 2024, Wang et al. 2024, Hauru–Van Damme–Haegeman, Nomura–Imada, etc.).
   - Be **100% honest** on novelty tags: distinguish floating-point SDP / RDM numerical lower bounds (which are NOT computer-verified exact rational certificates) from exact rational / computer-assisted certified lower bounds, and compare honestly against BOTH! Never overclaim `N1` if a stronger certified rational bound exists; clearly note exact numerical gaps to both floating-point SDP bounds and variational upper bounds.

3. **Run 3× R4 Parity & Complete Mutation Audit:**
   - Verify `verify_heisenberg_lti.py` has ZERO bare `assert`s, ZERO floats (`float`, `math.sqrt`, true division `/`), and ZERO external non-stdlib imports.
   - Run 3× R4 parity sequentially on `verify_heisenberg_lti.py`:
     - `python3 -I -B verify_heisenberg_lti.py`
     - `python3 -I -O -B verify_heisenberg_lti.py`
     - `python3 -I -B -W error verify_heisenberg_lti.py`
     Confirm exit code `0`, empty stderr, and byte-identical stdout across all 3 runs; save stdout to `verification.txt` and record its exact SHA-256 and wall times / peak RSS in the report.
   - Run `python3 -I -B -W error mutate_heisenberg_lti.py` (making sure it covers ALL certificates in `certificates/`, including the fixed `b16` certificates, and kills 100% of mutations with 0 survivors); save output to `mutation_audit.txt`.

4. **Write Complete Self-Contained Mathematical Report (`OPUS25_HEISENBERG_LTI_REPORT.md`) & `SHA256SUMS`:**
   - Include:
     - Executive summary table of every certified exact-rational thermodynamic-limit lower bound (`p/q`, exact decimal, cluster size, symmetry orbits, block count, max block dimension, comparison vs Anderson/Barthel–Hübener/floating-point SDP/variational upper bounds, honest novelty tag).
     - Complete self-contained mathematical proof of the LTI (locally translation-invariant) / Anderson operator-sum decomposition theorem proving $H_N / N \ge e_{\text{LB}}$ for ALL finite $N$ and hence $e_0 = \lim_{N\to\infty} E_0(N)/N \ge e_{\text{LB}}$ for each lattice (1D chain, 2D Kagome, 2D Triangular, 2D Square $J_1$–$J_2$), plus the exact tiling variational upper-bound theorem (`square_J2_*_upper_tile4x4.json`) giving two-sided exact rational brackets $[e_{\text{LB}}, e_{\text{UB}}]$ on the 2D $J_1$–$J_2$ square lattice!
     - Exact explanation of the $SU(2)$ / $S^z$ + spatial symmetry block decomposition and exact integer/rational $LDL^\top$ / Cholesky positivity certification.
     - Full verification instructions, 3× R4 parity table + SHA-256, and mutation audit summary.
     - Zero `/home/` paths, zero internal workflow IDs, and zero assistant/tool/vendor names inside `OPUS25_HEISENBERG_LTI_REPORT.md`, `PRIOR_ART_HEISENBERG_LTI.md`, `verify_heisenberg_lti.py`, or `mutate_heisenberg_lti.py`.
   - Generate `SHA256SUMS` covering all deliverable files (excluding `.log` and `BRIEF_*`) and verify `sha256sum -c SHA256SUMS` exits `0`.
