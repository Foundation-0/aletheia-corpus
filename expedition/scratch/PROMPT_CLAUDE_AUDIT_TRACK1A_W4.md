Pure-mathematics and Lean 4 formal-verification blinded referee audit (number theory supercongruences and pure-Init Lean 4; zero ML/RL/inference scope).

Strict Blinded & Hygiene Rules:
- Never mention any AI model, vendor, CLI, or internal tracking codes in your audit report or receipt.
- Zero bare `assert` statements in any verification script you write or run.
- Keep local memory light: do NOT run heavy multi-GB builds if `MemAvailable < 2 GiB`; perform full line-by-line source/proof/axiom audit of `TateLift.lean` and state clearly whether Lean kernel re-execution was skipped due to RAM guard.

Files to audit:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md`
2. `/var/tmp/track1a_tate_twist_w4_lean/TateLift.lean` (plus `lakefile.toml` and `lean-toolchain` in that directory)
3. Author's verifier script(s) and `verify.log` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/`
(Note: an unfinished draft test script `/var/tmp/blind_check_tate_w4.py` exists — inspect or replace it with your own independent zero-shared-code exact verification script, running `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) with `0` bare asserts, keeping total runtime `<15s`!)

Audit Checklist:
1. **Lean 4 Source & Axiom Audit (`TateLift.lean`):** Check every `theorem`, `lemma`, `def`, `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `set_option`. Verify exact scope match between the 10 conditional algebra theorems in `TateLift.lean` and the claims in `FINDINGS.md` (flag any vacuous hypothesis, missing side condition, or overclaim).
2. **Mathematical Proof Audit (`FINDINGS.md`):**
   - Reflected two-moment proof for steps $s \in \{1, 2\}$ ($a=-4$, $p \ge 5$, $h = r + v_p(n)$): $v_p(\Delta_r) \ge 3h$, $v_p(D_3\Delta_r) \ge 4h - 1$, $v_p(D_4 D_3\Delta_r) \ge 5h - 4$, arbitrary slope $K+1$ with finite loss, and failure of naive triangular loss at $K=4$ (`p=5, m=-26, n=1, r=3 -> 11` vs `12`) and $K=6$ (`p=7`).
   - Two-step $p^5 L^2$ induction proving $v_p(Q_2 Q_1 \Delta_r) \ge 3r - 4$ + two initial bounds implies the inert-prime staircase $v_p(Q_0^{(1)}\Delta_r) \ge \lfloor 5r/2\rfloor - 2$. Check base cases, even/odd $r$ parity, and valuation inequalities line by line!
   - $m=0, p=5$ central-ratio proof of optimality of $3r-4$ at inert primes and failure of $Q_3 Q_2 Q_1$ (and $D_2 Q_3 Q_2 Q_1$) to reach slope 4, plus the $D_3 Q_3 Q_2 Q_1$ `4r-10` check.
   - Second-order constant-term reduction and exact identification of the remaining open mod-$N^2$ cancellation ($G(H - NH^2/2) \pmod{N^2}$).
3. **Independent Exact-Z/Q Verification (`3× -I` parity, `<15s` runtime):** Verify sharp witnesses and adversarial edge cases (negative $m$, $p \mid n$, inert vs ordinary primes, $s \in \{1,2,3,4,6\}$) independently from scratch.
4. **Deliverables:**
   - Write blinded referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_TRACK1A_TATE_TWIST_W4.md` with verdict `PASS`, `PASS_WITH_MINOR_NOTES`, or `BLOCK`, explicit blocking/minor item lists, and exact Draft-PR readiness conditions.
   - Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_w4_audit_receipt.txt` with Verdict, Blocking/Minor counts, Independent test counts + SHA-256, Lean audit status, and Report path.
