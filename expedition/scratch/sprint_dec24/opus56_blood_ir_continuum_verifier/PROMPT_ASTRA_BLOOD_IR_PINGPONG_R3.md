You are performing an adversarial cross-family ping-pong verification, hardening, and final seal of `blood-continuum-ai`, an exact-rational (`fractions.Fraction`) IR abstract-interpretation verifier (Interval + Affine/Zonotope + Lyapunov/Barrier domains) built in Round 1-2 inside:
`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_blood_ir_continuum_verifier/deliverable/`

`CUDA_VISIBLE_DEVICES=""` — do NOT touch the GPU.

### Existing Files Already Built in `deliverable/`
- `blood_continuum_ir.py`
- `abstract_domains.py`
- `check_certificate.py` (intended zero-shared-code independent stdlib verifier)
- `verify_continuum_suite.py`
- `mutation_tests.py`
- `certificates/T01..T18.json`

### Your Adversarial Ping-Pong Tasks
1. **Execute & Audit Everything:**
   - Run `python3 -I -B verify_continuum_suite.py`, `python3 -I -B check_certificate.py` (on all certificates `T01..T18`), and `python3 -I -B mutation_tests.py`.
   - Audit EVERY soundness-critical function in `abstract_domains.py`, `blood_continuum_ir.py`, and `check_certificate.py`:
     - Verify `check_certificate.py` has ZERO imports from `blood_continuum_ir.py` or `abstract_domains.py` (true zero-shared-code!).
     - Hunt actively for ANY subtle soundness bug, missing interval/affine remainder term, float leak, bare `assert`, skipped false control, or surviving mutant!
     - If you find ANY bug, unsoundness, or failing test/mutant, FIX it cleanly and record exact before/after evidence!
2. **Verify `3x R4` & Re-seal All 18 Certificates:**
   - Run `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_continuum_suite.py` and `check_certificate.py` (confirm byte-identical stdout SHA-256 and `0` bare `assert`s via `rg -n '^\s*assert\b'`).
   - Verify 100% of mutants in `mutation_tests.py` are killed (`0` excused).
3. **Write Clean Publication-Grade Documentation (ZERO internal IDs like `Track S*`/`EXP-*`/`SOP-*`/`LPI-*`/`CS-*`, ZERO `/home/` paths, ZERO em-dashes):**
   - `README.md`: architecture inspired by `anomalyco/blood`'s MIR verification passes, IR grammar, exact-rational abstract domains, certificate format, reproduction commands, honest scope limits.
   - `THEOREMS.md`: soundness theorems for exact-rational Interval, Affine/Zonotope, and Lyapunov/Barrier transfer functions, exact comparison vs interval-only wrapping effect, and explicit scope boundaries.
   - `FINDINGS.md` (`<= 38` lines): exact table of all 18 certified systems (`T01..T18`), false-control refutation counts, mutation kill counts, any adversarial soundness bugs you caught & patched in Round 3, `3x R4` SHA-256, and `SHA256SUMS` count.
4. **Seal `SHA256SUMS`:**
   - Generate sorted `SHA256SUMS` covering every file in `deliverable/` (including `certificates/*.json`) except `SHA256SUMS` itself; confirm `sha256sum -c SHA256SUMS` passes 100%, ZERO `__pycache__`, ZERO temp files.
