You are an independent blinded technical auditor and SOP-27 Why-Peel analyst.
Do NOT mention any model, vendor, CLI, or agent names anywhere in your outputs.

Target directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm

You have TWO required deliverables in that directory:

### Deliverable 1: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/SOP27_WHY_PEEL_OPUS56_V24.md`
Apply SOP-25 + SOP-27 recursive "Why?" peeling and the mandatory 4-test false-bedrock sieve (T1 prototype/capacity/bug split, T2 basis/metric/representation swap, T3 dual/quotient/inversion flip, T4 explicit true-bedrock certificate or `FALSE_BEDROCK_SUSPECT`) to BOTH Track A and Track B of `OPUS56_V24_REPORT.md`:
1. **Track B (General Rank-Deficit Lifting Lower Bound & `mu_i >= 2` across all 7 FMM schemes):**
   - Strip to bare operators: binary decomposition `D ≡ T (mod 2)`, parity defect `b(D) = (D-T)/2 mod 2`, Jacobian tangent space `im J_D`, flattening rank `mu_i(D) = min_X rk_{F2} flatten_i(b + J_D X)`, dual annihilator `lambda in ker J_D^T`.
   - Apply T1-T4 rigorously! Specifically examine the hidden scope boundary: Track B proves `Delta' >= max_i mu_i(D)` for *even-factor* extra terms `x_s = 2 e_s`. Test T3 (inversion/generalization): what happens for **unrestricted** extra rank-1 terms (`x_1` for `Delta=1`, or `x_1 + x_2` for `Delta=2` where `x_1 ≡ x_2 ≠ 0 mod 2`)? Note cleanly that for `Delta=1`, `D + x_1 ≡ T (mod 2)` forces `x_1 ≡ 0 (mod 2)` automatically, and for `Delta=2`, `x_1 ≡ x_2 (mod 2)` still yields flattening rank `<= 2` in all three modes — whereas `Delta >= 3` or non-local mod-2 decompositions (different `D'`) remain outside the local tangent bound!
   - Test T4 true-bedrock vs open boundary: `mu_i >= 2` is certified by exhaustive primal elimination (`2^{d_i}-1` vectors `p`), while `mu_i = 2 vs >= 3` remains open on 14/15 `4x4` modes (`f444` mode 1 hinted dim-2 feasible `p1=16, p2=2184` unverified), and the `f444` dual-certificate stream was unverified due to time cap.
2. **Track A (Ramsey Witness Audits, Non-Abelian Cayley Exclusions, Parity-Deficit Theorem):**
   - Strip to bare operators: parity of handshake sum `sum deg(v) = r |E|`, odd-order regularity obstruction (`r36_n17` 42 edges, `5^16 4^1`), Cayley inverse-class connection-set pruning, apex-transposition symmetry of `101 = 2x49 + 3` vs `86 = 83 + 3`.
   - Apply T1-T4 cleanly, explicitly logging that `D21` (`2^31` sets) rests on C++ exhaustive search only (Python recheck exceeded 120s).
3. **Cross-Pillar Exact-Operator Check (Law 5, 0 smuggling):** Check exact algebraic links to `Foundation-0/math0` (`fmm-oblique-and-lifting-obstructions` / parity obstructions) strictly via typed operators.

### Deliverable 2: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v24_pure_math_ramsey_fmm/AUDIT_FLASH_OPUS56_V24_VERDICT.md`
Run a strict 7-Gate Blinded Audit:
- **Gate 1 (Hygiene, Privacy & `apros`):** Scan ALL files listed in `SHA256SUMS` (and README) for `/home/<user>` paths, secrets, model/vendor/CLI names, or internal IDs (`V24`, `OPUS56`, `LOCAL*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `sprint_dec`). NOTE: Lean module namespace `V24` or doc mentions of `V24` MUST be flagged if they appear in PR-facing prose/paths so the shipping worker knows whether to rename or scrub them cleanly! Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <README> --dupes --strict` (`0/0` check).
- **Gate 2 (SHA256SUMS Integrity):** Run `sha256sum -c SHA256SUMS` inside the target directory (`54/54 OK`), and check for any untracked/binary/`.o`/`__pycache__` files in the deliverable tree.
- **Gate 3 (Lean 4.37.1 Fresh Verification & Axiom Audit):** Check ALL `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or Mathlib imports (`lake-manifest.json` packages `[]`). Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v V24` (and submodules if fast, cap `timeout 180`), and verify `#print axioms` on headline theorems uses at most `[propext, Classical.choice, Quot.sound]`.
- **Gate 4 (Python R4 Parity & Zero Bare Asserts):** Run an AST scan for bare `assert` statements across ALL `.py` files (confirm 0 bare asserts!). Run fast verification checks (`r36_n17`, `verify_mu.py echeck` on saved witnesses, and a quick subset of Track A/B scripts, each capped with `timeout 60`) under `-I -B`, `-I -O -B`, `-I -B -W error`.
- **Gate 5 (C++ Build & Gate-7 CodeQL `cpp/int-overflow` Pre-Check):** Inspect EVERY `.cpp` / `.hpp` file (`trackA/cayley.cpp`, `trackA/hverify.cpp` or similar, `trackB/mu.cpp`, `trackB/mu2.cpp`, etc.) for signed `int` / `int32_t` multiplications widened to `size_t`, `uint64_t`, `int64_t`, or pointer offsets! Compile each `.cpp` cleanly in `/tmp` with `g++ -O3 -Wall -Wextra -Werror` and remove `/tmp` test binaries afterward. List EVERY line that could trip GitHub CodeQL `cpp/int-overflow`!
- **Gate 6 (Mathematical & Novelty Honesty, Law 4):** Independently check the Lean proofs of `lift_expand`, `coset_reduction`, `lifting_lower_bound_mode1/2/3`, `dual_certificate_excludes`, and `ParityDeficit`; verify at least 2 saved `R+2` mod-4 witnesses (`c3` and `optf445`) directly by expanding mod 4; confirm Law-4 novelty tags (`N0`/`N1`/`N2 provisional`) and open caveats (`D21` C++-only, `f444` dim-2 unverified, `mu_i >= 3` open).
- **Gate 7 (PR-Readiness Checklist for `Foundation-0/math0`):** Give an exact remediation list (if any) for shipping cleanly to `Foundation-0/math0/studies/ramsey-and-mod4-lifting-bounds/` with 1st-run CI + CodeQL GREEN.

Rules:
- NO `sleep` loops. Cap every subprocess cleanly (`timeout 120`, Lean `timeout 180`).
- `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`, `CUDA_VISIBLE_DEVICES=""`.
- Start `AUDIT_FLASH_OPUS56_V24_VERDICT.md` with a clear `VERDICT: PASS` / `PASS_WITH_PR_COPY_FIXES` / `FAIL` line and concise Gate 1-7 table.
