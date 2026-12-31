# Flagship Study Packaging (`Foundation-0/math0`): Three-Term Arithmetic Progression Lower Bound `C <= 2.504481` via Folded-Seam Certificate (`580733/1000000`)

Package our independently audited folded-seam 3-AP lower bound breakthrough into a self-contained, publication-grade 9-file study at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/three_ap_folded_seam_rate_580733_bound_2504481/`

## Source Material (Read BOTH completely!)
1. Full derivation & certificate report:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/CLOUD6_ERDOS142_FOLDED_SEAM_RESULT.md`
2. Verified exact rational certificate script (`3-mode byte-identical SHA 3a599e1064b0...`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/verify_cloud6_erdos142_folded_seam.py`
3. Independent referee audit report (`PASS_WITH_FIXES | P0: 0 | P1: 1 | P2: 7` — YOU MUST CLOSE EVERY SINGLE P1 AND P2!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_cloud_blitz_dec31/AUDIT_OPUS_ERDOS142_RECORD_VERDICT.md`
4. Reference `Foundation-0/math0` 9-file study exemplar (for exact 9-file structure, `pthread_sigmask` + `SIGTERM`-grace -> `SIGKILL` process-group reaper, paired semantic mutation harness, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`, and `apros` prose style):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds/`
5. Mandatory external writing skill (`apros`):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Mandatory P1 + P2 Closures (ALL 8 MUST BE CLOSED!)
1. **Close `P1-1` (Folded-integral switch-point invariance lemma & machine check):**
   - Prove the exact lemma in `MANUSCRIPT.md` for BOTH cases (`X_e < 0` where `M >= m(X_e) > 0` so `C(X_e) < 1/2 < M + 1/2`, and `X_e >= 0` where `X_0 >= -0.3` gives `-0.0295 <= M <= 0.02445`, low arguments `>= 0.607 > p*`, high arguments `>= 0.5688 > p*`, so `P = 1` on both branches across the shift strip `[1/2, 1/2 + M]`).
   - Add an explicit exact rational check in BOTH `verify_folded_seam.py` AND `independent_oracle.py` (verifying `c - 4*m(a) > p*` and exact folded-integral equality over the shift strip on every enlarged/folded seam row!).
2. **Close `P2-1` (Define `C` explicitly & accurate 3-AP scope):**
   - State explicitly upfront: this bounds `r_3(N) >= N * 2^{-(C + o(1)) sqrt(log_2 N)}` for three-term arithmetic progressions (Behrend/Elkin/Green–Wolf/Hunter-style folded-seam constant), NOT four-term arithmetic progressions and NOT a resolution of Erdős #142.
   - Cite the prior folded-seam benchmark accurately: `3629/6250 = 0.580640` (`C <= 2.5049`, `3,525` intervals) vs our exact `580733/1000000 = 0.580733` (`C <= sqrt(8 log_2(1000000/580733)) < 2.50448090870 < 2.504481`, `1,168` intervals — `+93/10^6` exact rate gain, `-0.000419` sharper constant, `3.02x` fewer certificate intervals!).
3. **Close `P2-2` (Real independent 2D polygon / zero-shared-code exact oracle):**
   - Do NOT claim an unshipped polygon integration! Instead, implement `independent_oracle.py` as a genuine zero-shared-code exact `Fraction` verifier that:
     (a) independently cross-checks the 1D folded-seam primitives against direct 2D rational polygon / piecewise-linear Gauss–Green / exact trapezoid-triangle decomposition on the exact 2D feasible domain (zero floats!), AND
     (b) independently checks every one of the 1,168 certificate intervals, all ordinary/enlarged margins, and the exact rational logarithm bound `2^{2.504481^2 / 8} > 1000000/580733` using exact integer powers!
4. **Close `P2-3` (Finite recursion test with block size `>= 5` exercising non-zero `memory`!):**
   - Add an explicit finite-recursion verification test with block size `5` (and/or `6`) where `left >= 4` triggers enlargement at a NON-FIRST coordinate with `memory != 0`, explicitly verifying `beta*kap*memory` and `sig*kap**2*memory`!
5. **Close `P2-4` & `P2-5` (Machine-check Lemma 1 base cases & document terminal row):**
   - Explicitly machine-check Lemma 1 row widths `> 1/10`, state containment, base cases `n = 1, 2, 3`, and document & check the terminal row (`phases in (0.08, 0.12) -> defect in (-0.08, 0.08)`).
6. **Close `P2-6` & `P2-7` (Calibrated title/prose + consistent filenames):**
   - Calibrated, modest British-English prose (`apros` voice — zero hype like "RECORD BROKEN", zero em-dashes `—` or en-dashes `–`, zero internal IDs, zero model/CLI/vendor names, zero `/home/` paths!).
   - Clean consistent filenames across all 9 files!

## Exact 9-File Layout
1. `README.md`
2. `MANUSCRIPT.md`
3. `CERTIFICATES.json` (exact rational certificate data — all 1,168 intervals + parameters + verified margins as exact strings/integers)
4. `verify_folded_seam.py` (standalone exact stdlib `int`/`Fraction`, zero floats, zero bare `assert`s — raises explicit `ValueError`/`RuntimeError` so `-O` cannot strip checks!)
5. `independent_oracle.py` (zero-shared-code independent verifier with 2D polygon cross-check + block-size `>= 5` nonzero-memory recursion test + P1-1 strip lemma check!)
6. `mutate_folded_seam.py` (paired semantic mutation harness: `>=14` targeted mathematical mutants — e.g. wrong rate, dropped P1-1 strip check, tampered interval endpoint, wrong logarithm inequality, broken carry exclusion, broken `memory` propagation, wrong seam floor, skipped terminal row — run in both `-I -B` and `-I -O -B` modes with `crash_as_kill = 0` AND a wrong-scorer negative control!)
7. `verify_bundle.py` (self-verifying bundle runner with `pthread_sigmask`, process-group `SIGTERM`-grace -> `SIGKILL` reaper, self-test for reaper, generous `OVERALL_SECONDS=600` / `MATH_SECONDS=480` deadlines so it never flakes under load, verifies `SHA256SUMS.txt` + `BUNDLE_RECEIPT.json` + both verifiers + mutation harness!)
8. `BUNDLE_RECEIPT.json`
9. `SHA256SUMS.txt`

## Mandatory Acceptance Gates (Run & Confirm ALL Before Finishing!)
1. `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0 failure(s), 0 warning(s)`!
2. Zero leaks: `rg -i -l '/home/|ASTRA|OPUS|SOL-|QWEN|LPI-|SOP-|claude|anthropic|openai|mistral|qwen|gemini|codex|vibe|CLOUD6|CLOUD-ASTRA' .` -> 0 matches!
3. `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`!
4. Run `verify_bundle.py --root . --check` in ALL 4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, AND read-only `chmod -R a-w` copy in `/dev/shm/`): all 4 MUST exit `0`, produce `0 B` stderr, and have **byte-identical stdout SHA-256**!
5. `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc'` empty) and exact file count `= 9`!
6. Write a concise `<=20`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SOL47_FOLDED_SEAM_2504481_RECEIPT.md` with all exact hashes, mutant counts, and P1/P2 closure matrix.
