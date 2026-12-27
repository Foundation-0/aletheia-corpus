Resume and CLOSE the Connected k=4 Taletskii `V_5–V_6` seam strike already in progress!

CRITICAL — ALL YOUR WORK IS INTACT IN `/tmp/talet/`:
- `sixrow3` (C++ generator), `six3.bin` (22 MB precomputed six-rows), `v/bin/python` (solver venv), `lp5.py`, `binlp.py`, `oldcheck.py`, `toll.py`, `toll2.py`, `rows.py`/`rows2.py`, and pickled partial solutions (`j_1-4-7-10-13_min.pkl`, `j_1-4-7-10-13_0.0.pkl`, `j_1-4-7-10-13_-0.0002.pkl`, `j_2-7-12_min.pkl`, `j_1-8-14_min.pkl`).
- Your final `lp5.py 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15 min 800 v` run reached iteration 3 in 78 seconds with:
  `0 theta -0.058796 kOptimal rows 17387 new 20186 worst -3.4e+04 12s`
  `1 theta -0.012060 kOptimal rows 53193 new 12837 worst -5.1e+05 25s`
  `2 theta -0.004578 kOptimal rows 97985 new 3929 worst -2.2e+05 54s`
  `3 theta -0.003679 kOptimal rows 121879 new 870 worst -1.2e+04 78s`
  before the previous 20-minute wall-clock timeout terminated the process group!

Immediate execution plan (DO NOT rebuild `/tmp/talet` from scratch — resume straight from it!):
1. Re-run `lp5.py` (or finish whichever joint/rationalized certificate closes the `V_5–V_6` seam — or, if a genuine obstruction emerges at convergence, extract the exact minimal rational dual Farkas certificate proving the obstruction!).
2. Convert the converged certificate to exact rational (`fractions.Fraction` / integer) Bernstein coefficients and verify ALL exact degree-5 and degree-6 Bernstein constraints + ALL port/pad/switch/edge-transfer inequalities with **ZERO floats and ZERO bare `assert`s** (explicit `if not ...: raise RuntimeError(...)`), including negative/fault-injection controls!
3. Write ALL deliverables directly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_taletskii_v5v6_seam/` (incrementally so nothing is stranded in `/tmp/`!):
   - `verify_taletskii_456_full.py` (self-contained exact integer/`Fraction` verifier, ZERO external solver dependency to verify!)
   - `cert_456_full.json` (exact rational certificate closing `{4,5,6}` with `V_5–V_6` edges, OR exact Farkas obstruction certificate if obstructed)
   - `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out` (**3x R4 byte-identical** stdout across `-I -B`, `-I -O -B`, `-I -B -W error`!)
   - `PROOF_V5V6_CLOSURE.md` (complete self-contained proof / theorem / honest Law-4 scope boundary + brief SOP-27 Why-Peel!)
   - `FINDINGS.md` (strictly <= 30 lines: exact theorem/obstruction statement, verified coefficient counts, exact bound `< (ln 2)/4`, R4 stdout SHA-256, file list)
   - `SHA256SUMS` verified `OK` with `sha256sum -c SHA256SUMS`.

Keep `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`. You have a fresh 20-minute window — nail the closure cleanly!
