Pure-mathematics and Lean 4 formal-verification blinded referee audit (number theory supercongruences and pure-Init Lean 4; zero ML/RL/inference scope).

### Strict Blinded, Speed & Hygiene Rules
- Never mention any AI model, vendor, CLI, or internal tracking codes in your audit report or receipt.
- Zero bare `assert` statements in any verification script you write or run.
- **FAST & BOUNDED:** Do NOT read `data.csv` (667 KB) or `jobs.txt` (78 KB). Do NOT run `lake build` or `lean` locally (`MemAvailable < 2 GiB`); perform full line-by-line source/proof/axiom audit of `TateLift.lean` + `lean.log` and state clearly that local Lean kernel re-execution was skipped due to the RAM guard.
- In your independent Python verification script, use modular reduction mod `p^(v+2)` (or small fast cases `r<=4`, plus direct modular binom/Lucas computation for sharp witnesses like `p=5, K=4, m=-26, n=1, r=3` and `p=7, K=6`) so the ENTIRE script runs in `<5 seconds` under `3× -I`!

### Exact Files to Audit (ALL in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/`)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md` (`18 KB`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/TateLift.lean` (`7 KB`) + `lakefile.toml` + `lean-toolchain` + `lean.log`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/verify.py` (`5.6 KB`) + `verify.log` (`5.2 KB`) + `grid.cpp` (`3 KB`)

### Audit Checklist
1. **Lean 4 Source & Axiom Audit (`TateLift.lean` & `lean.log`):** Check every `theorem`, `lemma`, `def`, `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `set_option`. Verify exact scope match between the conditional algebra theorems in `TateLift.lean` and the claims in `FINDINGS.md` (flag any vacuous hypothesis, missing side condition, or overclaim).
2. **Mathematical Proof Audit (`FINDINGS.md`):**
   - Reflected two-moment proof for steps $s \in \{1, 2\}$ ($a=-4$, $p \ge 5$, $h = r + v_p(n)$): $v_p(\Delta_r) \ge 3h$, $v_p(D_3\Delta_r) \ge 4h - 1$, $v_p(D_4 D_3\Delta_r) \ge 5h - 4$, arbitrary slope $K+1$ with finite loss, and failure of naive triangular loss at $K=4$ (`p=5, m=-26, n=1, r=3 -> 11` vs `12`) and $K=6$ (`p=7`).
   - Two-step $p^5 L^2$ induction proving $v_p(Q_2 Q_1 \Delta_r) \ge 3r - 4$ + two initial bounds implies the inert-prime staircase $v_p(Q_0^{(1)}\Delta_r) \ge \lfloor 5r/2\rfloor - 2$. Check base cases, even/odd $r$ parity, and valuation inequalities line by line!
   - $m=0, p=5$ central-ratio proof of optimality of $3r-4$ at inert primes and failure of $Q_3 Q_2 Q_1$ (and $D_2 Q_3 Q_2 Q_1$) to reach slope 4, plus the $D_3 Q_3 Q_2 Q_1$ `4r-10` check.
   - Second-order constant-term reduction and exact identification of the remaining open mod-$N^2$ cancellation.
3. **Independent Exact-ℤ/ℚ Verification (`3× -I`, `<5s` runtime):** Inspect, fix if needed, or replace the staged script `/var/tmp/blind_verify_tate_w4_clean.py` (ZERO bare `assert`s, `PYTHONDONTWRITEBYTECODE=1`) verifying the sharp witnesses and adversarial edge cases (negative $m$, $p\mid n$, inert vs ordinary primes, $s \in \{1,2,3,4,6\}$, `p=5, K=4` `11 vs 12`, `p=7, K=6`, `m=0, p=5` inert staircase). Run `-I -B`, `-I -O -B`, `-I -B -W error`!
4. **Deliverables:**
   - Write blinded referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_TRACK1A_TATE_TWIST_W4.md` with verdict `PASS`, `PASS_WITH_MINOR_NOTES`, or `BLOCK`, explicit blocking/minor lists, and Draft-PR readiness conditions.
   - Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_w4_audit_receipt.txt` with Verdict, Blocking/Minor counts, Independent test counts + script SHA-256, Lean audit status, and Report path.
