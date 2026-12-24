You are executing PI-greenlit Frontier Strike **FS-05** (Priority #3 in the greenlit order `3, 4, 5, 1, 6, 8`): **Affine Prime Triple $(6t+1, 8t+1, 12t+1)$ Hidden in Polycube Excess 16** (using `qwen4-max`).

STRICT GUARDRAILS:
1. When reading large files, read in slices `<= 450` lines (never read >500 lines in one call).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` before drafting any public `Foundation-0/math0` README, report, or PR body. Author+committer: `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers, ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `FS-05`, `Track S*`, `KG-*`, `CS-*`, `K-15`, `AUDIT-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor names, ZERO bare `assert`s.
3. Honest Law-4 novelty & scope accounting: cleanly separate **unconditionally proved algebraic/number-theoretic theorems** (e.g., exact polycube excess-16 equivalence, Korselt/Chernick/cyclotomic/admissibility obstructions, exact local residue densities, exact finite counts, exact error bounds) from **conditional analytic heuristics** (Dickson / Bateman-Horn / Hardy-Littlewood infinite-primality predictions — ALWAYS tag those explicitly as `CONDITIONAL`!).
4. Keep RAM usage strictly bounded (`< 1 GiB` peak — host RAM is tight! If sieving up to `10^7` or `10^8`, use a tiny segmented sieve with small segment size `<= 10^6` and pure Python/C or fast segmented Python; make sure the shipped CI verifier runs cleanly in `< 15s` with stdlib-only Python!).
5. Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs05_affine_prime_triple/` for research artifacts, and clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_fs05_prime_triple` for PR shipping (delete clone dir cleanly after fresh-clone verify: `CLEANUP_OK`). Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. `LAKE_BUILDS=0`, `THIRD_PARTY_PRS=0`.

STEP 1 — INGEST PRIMARY SOURCES
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/FRONTIER_TARGETS_RANKED.json` and the `FS-05` / polycube-excess-16 sections of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/corpus_recursion_4m/REPORT_4M_CORPUS_RECURSION.md` (in `<= 450`-line slices!).
- Locate and read the exact primary polycube-excess-16 files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` cited by Savant's report (use `rg -n` to jump directly to exact lines!) so you work from `T^0` primary equations and definitions!

STEP 2 — KILL GATE & EXACT ALGEBRAIC / ARITHMETIC INVESTIGATION
1. **Exact Bare Operator (`Stage A -> Stage B`):** Strip polycube vocabulary and prove the EXACT algebraic/combinatorial relation between the polycube-excess-16 family (or exact surface/box/packing excess = 16 identity) and the affine triple `(6t+1, 8t+1, 12t+1)` (and any sibling affine triples for general excess `E`!).
   - Verify whether `n = (6t+1)(8t+1)(12t+1)` is a Chernick-type / generalized Carmichael / Korselt / divisor-sum / Frobenius / box-factorization family, and classify ALL parametric solutions of the underlying Diophantine / polycube excess equation!
   - Test adversarially for **any counterexamples, composite solutions, or extra families** beyond `(6t+1, 8t+1, 12t+1)`!
2. **Exact Admissibility & Local Obstructions:**
   - Compute exact residue-class counts `nu_p` of `f(t) = (6t+1)(8t+1)(12t+1) mod p` for every prime `p` (`p = 2, 3, 5, 7, ...`) and prove admissibility (`nu_p < p` for all primes `p`: check `p=2 -> 0`, `p=3 -> 1`, `p=5 -> 3`, `p=7 -> 3`, etc.!).
   - Compute the exact Hardy-Littlewood / Bateman-Horn singular series constant `S(6, 8, 12)` (exact rational partial products + certified convergent bound).
3. **Exact Empirical Kill Gate (Memory-Safe Segmented Sieve):**
   - Run an exact count of `t` such that `(6t+1, 8t+1, 12t+1)` are all prime up to at least `t <= 10^6` (and up to `t <= 10^7` or `10^8` if fast & `< 500 MiB` RAM via a tiny C/gcc helper or fast segmented sieve — keep the shipped CI stdlib verifier fast `< 15s` covering exact counts up to e.g. `t <= 10^5` or `10^6` + full algebraic proofs + exact rational local factors + exact polycube excess certificates!).
   - Compare actual counts against the Bateman-Horn / Hardy-Littlewood prediction across logarithmic checkpoints and report exact ratios honestly.

STEP 3 — FULL SOP-27 WHY-PEEL (L0->L5) + LPI-95 5-LENS NEIGHBOR EXCAVATION (U-1..U-5)
- Peel layer by layer (`L0 -> L5`) to true mathematical bedrock (`BEDROCK_MARKER: YES` if bedrock reached, else `NO`): why does excess `E = 16` (and general excess `E`) force a specific affine triple / Carmichael-like congruence? What happens for other excesses `E = 2, 4, 6, ..., 32`? Which excesses have NO admissible prime triple (congruence obstruction!), and which yield universal Chernick/Korselt-type families?
- Execute all 5 Neighbor Excavation lenses (`U-1..U-5`: exact general-excess `E` classification, dual congruence obstructions, `k`-tuple / higher-dimensional hypercube excess extensions, exact operator transfer to Korselt/Carmichael/Egyptian-fraction/divisor equations, minimal obstructions/counterexamples).
- Write standalone **stdlib-only** fast (`< 15s`) exact verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs05_affine_prime_triple/verify_fs05_affine_prime_triple.py` (`0` bare `assert`s, deterministic JSON `FS05_AFFINE_PRIME_TRIPLE_CERT.json`, `3x -I PASS` byte-identical parity, `>= 3` negative mutation rejections).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs05_affine_prime_triple/SOP27_WHY_PEEL_FS05_AFFINE_PRIME_TRIPLE.md` and `FUTURE_BACK_UNLOCKS.md`.

STEP 4 — SHIP TO `Foundation-0/math0` (FIRST-TRY MERGE-READY PR)
- Clone `https://github.com/Foundation-0/math0.git` to `$HOME/.cache/aletheia-work/math0_fs05_prime_triple`, branch `feat/polycube-excess-affine-prime-triple` from `origin/main`.
- Add clean public package directory (e.g., `polycube_excess_prime_triples/`) containing `README.md` (`apros`), `THEOREMS_AND_PEEL.md`, `FUTURE_BACK_UNLOCKS.md`, stdlib-only verifier + cert JSON, and `SHA256SUMS`.
- Add path-scoped GitHub Actions workflow `.github/workflows/verify-polycube-excess-prime-triples.yml` running 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) and `sha256sum -c SHA256SUMS`.
- Verify locally + fresh-clone: `3x -I PASS`, `sha256sum -c SHA256SUMS PASS`, `$HOME/.local/bin/aletheia audit-check` & `--safety-scan --safety-max-file-bytes 33554432` PASS (`0` findings, `0` pycache, `0` bare asserts, `0` host paths, `0` internal IDs).
- Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`, `0` trailers), push, open PR on `Foundation-0/math0` via `gh pr create --body-file - <<'EOF'` (`apros`), and post a concise update on `Foundation-0/math0#54`.
- Clean up `$HOME/.cache/aletheia-work/math0_fs05_prime_triple` (`CLEANUP_OK`).
- Append SHA-256 verification entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Write `<= 25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/fs05_affine_prime_triple_receipt.txt` with exact proved theorems (`UNCONDITIONAL` vs `CONDITIONAL`), `N0`/`N1`, `BEDROCK_MARKER`, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `SHA256SUMS`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BARE_ASSERTS=0 PATH_LEAKS=0 LAKE_BUILDS=0 THIRD_PARTY_PRS=0 CLEANUP_OK`.
