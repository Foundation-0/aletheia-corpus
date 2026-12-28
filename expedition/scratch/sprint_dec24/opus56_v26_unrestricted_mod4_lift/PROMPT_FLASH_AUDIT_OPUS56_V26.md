You are an independent blinded technical auditor and SOP-27 Why-Peel analyst.
Do NOT mention any model, vendor, CLI, or agent names anywhere in your outputs.

Target directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift

You have TWO required deliverables in that directory:

### Deliverable 1: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/SOP27_WHY_PEEL_OPUS56_V26.md`
Apply SOP-25 + SOP-27 recursive "Why?" peeling and the mandatory 4-test false-bedrock sieve (T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT`) to the breakthroughs in `OPUS56_V26_UNRESTRICTED_MOD4_LIFT_REPORT.md`:
1. **Even-factor restriction = false bedrock for flattening rank, TRUE bedrock for tensor rank (`even_sum_halves_rank_le` vs `2W` Segre tangent counterexample):**
   - Strip to bare algebraic operators: integer rank-1 sum `sum_{s<=Delta} x_s = 2E`, flattening rank `rk_{F2} flatten_i(E) <= rk_Q(flatten_i(E)) <= Delta` (minors reduce mod 2!) vs tensor rank over `F_2` jumping from `2` to `3` via `W`-state tangent vector (`(1,0)^3 + (3,2)(x)(1,2)(x)(1,2) ≡ 2W mod 4`, `σ_2 ∪ Tan`, `244/256` vs `190/256` in `2x2x2`).
   - Apply T1-T4: Why does `optf444` have `μ = (2,2,2)` yet `0` hits across `136 x 65535` multilinear `(2,2,2)` boxes? Because `μ_i = 2` independently per mode is far weaker than simultaneous multilinear rank `(2,2,2)` inside `σ_2 ∪ Tan`!
   - Tag `T4` explicitly: `Δ >= max_i μ_i(D)` and `μ_i >= 2` (ruling out ALL unrestricted local `R+1` lifts for all 7 schemes) are CERTIFIED TRUE BEDROCK (Lean fresh check + independent dual-cert replay for `f444`); `R+2` (`47 -> 49`) exclusion remains OPEN (`0` hits on partial box scan is evidence, NOT proof).
2. **Cross-Pillar Exact-Operator Check (Law 5, 0 smuggling):** Map exact operators (`σ_2 ∪ Tan`, integer-halving flattening-rank bound, dual annihilator certificates) to `Foundation-0/math0` without vocabulary smuggling.

### Deliverable 2: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v26_unrestricted_mod4_lift/AUDIT_FLASH_OPUS56_V26_VERDICT.md`
Run a strict 7-Gate Blinded Audit (CPU-only, `CUDA_VISIBLE_DEVICES=""`):
- **Gate 1 (Hygiene, Privacy & `apros`):** Scan ALL 53 files in `deliverable/` for `/home/<user>` paths, secrets, `Co-Authored-By`, model/vendor/CLI names, or internal IDs (`V24`, `V26`, `OPUS56`, `LOCAL*`, `CLOUD*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `sprint_dec`). Note any attribution URLs in `data/seeds/NOTICE` / `LICENSE.flips`. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0`!).
- **Gate 2 (SHA256SUMS Integrity):** Run `sha256sum -c SHA256SUMS` inside `deliverable/` (`53/53 OK`), confirm ZERO binaries / `.o` / `.lake` / `__pycache__` / `67 MB` cert streams in `deliverable/`.
- **Gate 3 (Lean 4.37.1 Fresh Verification & Axiom Audit):** Check ALL `.lean` files in `deliverable/lean/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or Mathlib imports (`lake-manifest.json` packages `[]`). Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Mod4Lifting` (cap `timeout 180`), verify `#print axioms` on all 14 headline theorems uses at most `[propext, Classical.choice, Quot.sound]`, and DELETE `.lake/` afterward so `deliverable/` stays pristine!
- **Gate 4 (Python R4 Parity & Zero Bare Asserts):** AST scan ALL `.py` files in `deliverable/` for bare `assert`s (`0`!). Run `small_cases.py` and `verify_witness.py` on at least 2 saved `μ = 2` witnesses (including `f444` mode 1!) under `-I -B`, `-I -O -B`, and `-I -B -W error` (`timeout 60` each), checking identical stdout and zero ResourceWarnings!
- **Gate 5 (C++ `-Wall -Wextra -Werror` & PROACTIVE CodeQL `cpp/int-overflow` Pre-Check):** Inspect `lift.cpp` and `verify_cert.cpp` line-by-line (note the report explicitly flagged "Small bounded bit-position products (`w * 64`, 2x2x2 codes) remain in int" — check EVERY SINGLE ONE for widening to `size_t`/pointer/shift overflow!). Compile cleanly in `/tmp` with `g++ -std=c++17 -O3 -Wall -Wextra -Werror`, test `verify_cert` tamper check if quick, and delete `/tmp` binaries!
- **Gate 6 (Independent Mathematical Check, Law 3 & 4):** Independently check `(1,0)^3 + (3,2)(x)(1,2)(x)(1,2) ≡ 2W (mod 4)` and `rk_{F2}(W) = 3` + flattening ranks `(2,2,2)`, check `even_sum_halves_rank_le` Lean proof soundness, check at least 2 independent mod-4 witness expansions (`f444` m1 and `optf444`), confirm honest Law-4 novelty tags (`N0`/`N1`/`N2 provisional`) and open `R+2` caveat!
- **Gate 7 (PR-Readiness Checklist for `Foundation-0/math0`):** List exact file list and any tiny PR-copy fixes needed (e.g. `w * 64` int->size_t casts if any, `lean-toolchain` stays `v4.37.1` matching recent `math0` PRs `#421..#424`!) so Nano ships PR #99 (`studies/unrestricted-mod4-tensor-lifting/`) 100% CI + CodeQL GREEN on the first run!

Rules:
- STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.
- NO `sleep` loops. Cap every subprocess cleanly (`timeout 120`, Lean `timeout 180`).
- Start `AUDIT_FLASH_OPUS56_V26_VERDICT.md` with a clear `VERDICT: PASS` / `PASS_WITH_PR_COPY_FIXES` / `FAIL` line and concise Gate 1-7 table.
