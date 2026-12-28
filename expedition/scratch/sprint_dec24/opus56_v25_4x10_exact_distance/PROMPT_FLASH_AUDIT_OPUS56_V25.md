You are an independent blinded technical auditor and SOP-27 Why-Peel analyst.
Do NOT mention any model, vendor, CLI, or agent names anywhere in your outputs.

Target directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance

You have TWO required deliverables in that directory:

### Deliverable 1: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance/SOP27_WHY_PEEL_OPUS56_V25.md`
Apply SOP-25 + SOP-27 recursive "Why?" peeling and the mandatory 4-test false-bedrock sieve (T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT`) to the decisive surprise in `OPUS56_V25_4X10_EXACT_DIST_REPORT.md`:
1. **Why did a weight-19 non-cofactor logical exist on `P=61` despite cofactor ceiling `24` (and monotone block-count drop `24 -> 23 -> 21 -> 19` across `5 -> 6 -> 7 -> 10` blocks)?**
   - Strip to bare coding-theory / polynomial-algebra operators: a `4x10` quasi-cyclic parity-check matrix over `GF(2)[t]/(t^P - 1)` has rate `1 - 4/10 = 0.6` (`k = 2P` for CSS), whereas any 5-block shortened subcode (`4x5`) has rate `0.2` (minimal syzygy space = 1D cofactor!). Expanding from `5` to `10` column blocks increases the kernel dimension from `P` to `6P`, allowing sparse multi-block cancellations whose per-block polynomial weight is only `1..4`!
   - Apply T1-T4:
     - T1: Is weight `19` a bug in CSS construction or a real logical? Certified in Lean (`H_X v = 0`, `H_Z x = 0`, `|v cap x| = 3` odd) -> genuine logical!
     - T2: Was "cofactor ceiling = distance proxy" a false bedrock? YES — cofactor weight only controls 5-block syzygies, NOT 6..10-block multi-syzygy words!
     - T3 (inversion/dual): What determines whether the `19`-parameter matching family can EVER reach `d >= 25` at `P=127` (`n=1270`), or does a universal 6..10-block low-weight logical family bound `d` independently of `P` (just as 5-block cofactors did)? Identify the exact falsifier (collision ISD / Stern / BPOSD on `P=127` or algebraic 6-block syzygy identity independent of `P`)!
     - T4: Certificate status — `d_Z(P=61) <= 19` is CERTIFIED TRUE BEDROCK (Lean fresh check); `d(P=127) >= 25` remains UNPROVED / OPEN (`d <= 36` upper bound only).

### Deliverable 2: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v25_4x10_exact_distance/AUDIT_FLASH_OPUS56_V25_VERDICT.md`
Run a strict 7-Gate Blinded Audit:
- **Gate 1 (Hygiene, Privacy & `apros`):** Scan ALL files in `deliverable/` for `/home/<user>` paths, secrets, `Co-Authored-By`, model/vendor/CLI names, or internal IDs (`V22`, `V23`, `V25`, `OPUS56`, `LOCAL*`, `CLOUD*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `sprint_dec`). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` (`0/0`!).
- **Gate 2 (SHA256SUMS Integrity):** Run `sha256sum -c SHA256SUMS` inside `deliverable/` (`29/29 OK`), confirm ZERO binaries / `.o` / `.lake` / `__pycache__`.
- **Gate 3 (Lean 4.37.1 Fresh Verification & Axiom Audit):** Inspect ALL `.lean` files in `deliverable/lean/` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or Mathlib imports (`lake-manifest.json` packages `[]`). Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Dist` (and submodules, cap `timeout 180`), verify `#print axioms` uses at most `[propext, Classical.choice, Quot.sound]`, and clean `.lake/` afterward so `deliverable/` remains pristine!
- **Gate 4 (Python R4 Parity & Zero Bare Asserts):** AST scan ALL `.py` files in `deliverable/` for bare `assert`s (`0`!). Run all fast Python verification scripts under `-I -B`, `-I -O -B`, and `-I -B -W error` (`timeout 60` each), checking identical stdout hashes!
- **Gate 5 (C++ `-Wall -Wextra -Werror` & CodeQL `cpp/int-overflow` Pre-Check):** Inspect EVERY `.cpp`/`.hpp` file in `deliverable/` line-by-line for signed `int` / `int32_t` multiplications widened to `size_t`/`uint64_t` or pointer offsets, or buffer overflows. Compile cleanly in `/tmp` with `g++ -std=c++17 -O3 -Wall -Wextra -Werror` and remove `/tmp` test binaries afterward!
- **Gate 6 (Independent Mathematical Witness Check, Law 3 & 4):** With your own independent tiny Python script (in `/tmp`, deleted afterward), rebuild `H_X`, `H_Z` for `P=61` from `deliverable/results/`, independently verify `H_X H_Z^T = 0`, row weight 8, `H_X v = 0`, `H_Z x = 0`, `wt(v) = 19`, `wt(x) = 99`, and `|v cap x| = 3` (odd)! Confirm honest Law-4 scope statements (especially the Lean sparse-row vs indicator gap and `P=127` open status).
- **Gate 7 (PR-Readiness Checklist for `Foundation-0/math0`):** List exact file list and any required PR-copy scrubs so Nano can ship PR #98 (`studies/pair-deleted-4x10-noncofactor-obstruction/`) 100% CI + CodeQL GREEN on the first run!

Rules:
- STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`.
- NO `sleep` loops. Cap every subprocess cleanly (`timeout 120`, Lean `timeout 180`).
- Start `AUDIT_FLASH_OPUS56_V25_VERDICT.md` with a clear `VERDICT: PASS` / `PASS_WITH_PR_COPY_FIXES` / `FAIL` line and concise Gate 1-7 table.
