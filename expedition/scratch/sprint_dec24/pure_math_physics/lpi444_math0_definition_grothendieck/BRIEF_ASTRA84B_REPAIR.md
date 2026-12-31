# Targeted Repair Brief: `ASTRA-84B-REPAIR` (Closing Blinded Audit `P1-1..3` & `P2-1..4`)

**Working Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/astra84_grothendieck_paradigm`
**Audit Verdict Reference:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/AUDIT_ASTRA84_VERDICT.md`

An independent cross-family mathematical audit confirmed **`P0: 0`** — every single theorem (Theorems 1 through 6) and displayed number reproduced under independent zero-shared-code exact arithmetic! Seven clean software-verification and documentation items (`P1-1..3`, `P2-1..4`) remain to be closed before publishing to `Foundation-0/math0`.

**Hard Constraints:**
- CPU-only exact arithmetic (`int`, `fractions.Fraction`, zero floats, zero `numpy`/`scipy`, zero bare `assert`).
- Always run Python with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`. Verify `PYCACHE=0` (`find . -name __pycache__ -o -name "*.pyc" | wc -l` == `0`).
- Preserve ALL 6 mathematical theorems and their exact mathematical conclusions intact (no mathematical regression!).
- Zero personal account names, zero `/home/<user>` paths, zero model/vendor/CLI names, zero internal IDs (`LPI-*`, `ASTRA-*`, `OPUS-*`, `SOP-*`, `P1-*`, `P2-*`), zero em/en dashes (`—`, `–`), zero `@`-mentions in ANY shipped file (including `.py` scripts!).

## Exact Items to Close (All 7 Required)

### P1-1 — Compute All `3 * 2^16 = 196,608` Facets & Verify Ray/Inequality Cone Equivalence
- In `verify_grothendieck_bridge.py` (around line 572), do **NOT** hard-code `3 * 2**16`!
- Exhaustively generate/verify ALL `3 * 2**16 = 196,608` sign-pattern facet functionals over the 51 primitive rays (testing validity on all 51 rays, tight-ray count `34` on every facet, and confirming facet count is computed from the exhaustive loop, plus verifying rank `26` on a deterministic family of faces covering all 3 block families and constructive ray-vs-inequality cone equivalence on deterministic exact test points — both interior points passing all inequalities & expressible as nonnegative combinations of the 51 rays, and exterior points violating at least one facet functional!).
- Also verify in `independent_checks.py` without shared code, and confirm halving or perturbing the facet computation fails both `verify_grothendieck_bridge.py` and `run_r4.py --write`!
- Keep total `run_r4.py --check --jobs 2` wall time reasonable (e.g., under ~60–120s; optimize the inner exact-integer loop cleanly using fast bitmask/precomputed dot products over `int`!).
- Also add a concise explicit note in `MANUSCRIPT.md` / `STUDY_REPORT.md` clarifying that `51 = 3 + 48` rays hold for the explicit integer coordinate lattice (16 units per octonion slot), whereas the Coxeter maximal order (`240` units per slot) yields `3 + 720 = 723` rays under the same trace gate — so readers cannot conflate the two lattices.

### P1-2 — End-to-End Theorem 5 Reconstruction from the 84 Readings Alone + `F_4`-Rotated & Singular Inputs
- In `verify_grothendieck_bridge.py` (around line 384) AND in `independent_checks.py` (with zero shared code!), implement genuine **end-to-end reconstruction** of `Q_8^2` starting **ONLY from the 84-entry inverse-Lefschetz table** (recovering the binary norm pencil and pair `(A, B)` directly from the table, NOT receiving pre-normalized `(A, B)` from the caller!).
- Test this end-to-end table-only reconstructor on:
  1. Multiple dense rational Albert triples with **permuted eigenvalue orders** AND **explicit rational `F_4` (or `SO(8)` / `Spin(8)` triality / Jordan automorphism) rotations**, verifying exact invariance and exact equality with `Q_8^2`!
  2. Singular strata (repeated eigenvalue pairs, scalar `A`, zero `A`, rank-one `A`, zero slots, `v = 0`, diagonal `B`, `C = I`, and nondegenerate `(A, B)` with degenerate `Z`), verifying `h = 0 => Q_8 = 0` with zero division-by-zero and exact recovery whenever `h != 0`!
  3. Collision-family 4-entry sufficiency (`033, 036, 066, 333`) and unrecoverable sign witness (`Q_8 = +4` vs `-4` sharing identical 84-entry tables).

### P1-3 — Bind Key Prose Numbers Directly to Computed Values & Add Code/Input Mutants Hitting Internal Logic
- **Prose-to-value numeric binding:** In `verify_grothendieck_bridge.py`, parse and verify ALL key displayed numbers and crucial logical clauses directly out of `MANUSCRIPT.md` and `STUDY_REPORT.md` against the **live computed values** (NOT merely comparing file SHA-256 digests!) — specifically including `-512`, `-8192`, `2h`, `84`, `177705`, `921510`, `116235`, `683/13505`, `-147/13505`, `32055`, `1620/18033911`, `433350/45395707`, `208360944/226978535`, `7717/18125`, `641/1152`, `194323/308357`, `630`, `51`, `27`, `196608`, `57600`, `75`, `150`, and key logical statements (e.g., `"If h = 0"` / singular-branch rule) so that even a resealed prose edit (`--write`) immediately FAILS `verify_grothendieck_bridge.py`!
- **Real internal code & input mutants:** Extend `mutate_grothendieck_bridge.py` so that in addition to comparison/certificate mutants, it runs genuine **source-code mutations inside `derive()` and inside `independent_checks.py`** (including mutating determinant coefficients `-512`/`-8192`, Thm 4 tail/margin arithmetic, Thm 5 reconstruction branch & `h=0` guard, Thm 6 facet enumeration loop & ray-inequality test, Thms 1–3 fusion/Frobenius/cyclotomic formulas, and prose-binding checks) AND confirm every single mutant is killed (`0` survivors, `0` misattributions, `0` exception-only kills) and fails even on a fresh `--write`!

### P2-1 — Scrub Personal Username & Scan ALL Shipped Files (Including `.py` Scripts)
- Remove any literal personal username from `run_r4.py` (line 55)! Use only generic structural patterns (e.g., `r"/home/[A-Za-z0-9._-]+/"`, `r"/Users/[A-Za-z0-9._-]+/"`, model/vendor tokens built or matched cleanly without leaking personal names).
- Expand `run_r4.py`'s clean-room leak scanner so it scans **ALL 8 shipped files** (including `verify_grothendieck_bridge.py`, `independent_checks.py`, `mutate_grothendieck_bridge.py`, `run_r4.py`, `MANUSCRIPT.md`, `STUDY_REPORT.md`, `grothendieck_bridge_certificates.json`, and `R4_RECEIPT.json` — carefully avoiding self-matching only on generic pattern declarations).

### P2-2 — Complete Reproduction Instructions & Clear CPU Env Error Message
- Update `STUDY_REPORT.md` to state the exact self-contained reproduction command explicitly (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`) instead of referring vaguely to "the receipt instructions" (and also include the exact command string inside `R4_RECEIPT.json` under `"reproduce_command"`!).
- Update `run_r4.py`'s `FAIL CPU environment` check message so it explicitly names the required environment variables (`CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`).

### P2-3 — Cite `math0#523` for Theorem 5 Origin & Align Novelty Scope
- In `MANUSCRIPT.md` and `STUDY_REPORT.md`, explicitly cite `Foundation-0/math0#523` alongside `#531` as the origin of the Theorem 5 inverse-Lefschetz question on the compact real Albert algebra, and carefully align/justify the provisional novelty tag (`N1_prov` or clearly justified `N2_prov` distinguishing the global real-triple resolution and closed determinants from the open question posed in `#523`/`#531`).

### P2-4 — Remove or Replace Tautological Checks
- Audit `verify_grothendieck_bridge.py` and `independent_checks.py` and remove or replace any check that cannot fail (specifically `gcd(6, 0) == 6` and the redundant ray-value check following an equality that already implies it, plus any other trivial tautologies).

## Final Verification & Receipt
1. Run full R4 write + check + manifest verification:
   ```bash
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
   sha256sum -c SHA256SUMS.txt
   ```
2. Spot-test on temporary copies (then delete copies!) that:
   - Editing `-512` to `-521` or `630` to `640` or `51` to `53` in `MANUSCRIPT.md`/`STUDY_REPORT.md` FAILS even under `--write`!
   - Halving the facet computation in `verify_grothendieck_bridge.py` FAILS even under `--write`!
3. Confirm `PYCACHE=0` (`find . -name __pycache__ -o -name "*.pyc" | wc -l` == `0`), `8/8 SHA OK`, and zero personal username / host-path leaks across ALL 8 shipped files.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/astra84_grothendieck_paradigm/ASTRA84B_REPAIR_RECEIPT.md` summarizing each of the 7 closures (`P1-1..3`, `P2-1..4`), exact R4 counts, wall time, and exact SHA-256 of all 8 files in `SHA256SUMS.txt`.
