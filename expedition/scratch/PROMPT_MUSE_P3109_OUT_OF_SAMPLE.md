Perform a razor-sharp **OUT-OF-SAMPLE EXACT MOD-$p^2$ FALSIFICATION TEST** of our `SOP-27` Carry-Binomial Prediction at the newly discovered prime **`(s = 3, p = 3109)`** (and extend the `B_1(3,p)` / `B_1(4,p)` carry-prime hunt to $5 \le p \le 15,000$ + test the exact Tauraso/Sun identity $\sum_{k=1}^{(p-1)/2} \frac{\binom{2k}{k}}{k 4^k} \equiv 2 q_p(2) \pmod p$)!

CWD: `$HOME/Projects/expedition/scratch/track1a_p3109_prediction`
Reference inputs (read ONLY the exact definition of `Delta_1(s, p, m)` from `$HOME/Projects/expedition/scratch/track1a_symmetry_q21_mystery/verify_track1a_symmetry_q21.py` or `track1a_b1_carry_primes/verify_b1_carry_primes.py`!):

Tasks (ALL exact modular/integer arithmetic mod $p^2$ or $p^3$ — ZERO floats, ZERO bare `assert`s, fast in pure Python!):
1. **Out-of-Sample Falsifiable Prediction at `(s = 3, p = 3109)`:**
   - Using the EXACT definition of the depth-1 Bala supercongruence defect $\Delta_1(s, p, m)$ (computing in exact $\mathbb{Z}/p^3\mathbb{Z}$ or exact $\mathbb{Q}$ — watch `p = 3109` factors carefully so division by $p$ is exact using $p$-adic `(val, unit mod p^2)` representation!!):
   - Evaluate $v_{3109}(\Delta_1(s = 3, p = 3109, m))$ for **$m \in \{-2, -1, 0, 1, 2, 7, 137, 2026\}$** (`8` distinct values of $m$!).
   - **Matched Controls:** Also evaluate $v_p(\Delta_1(s = 3, p, m))$ at adjacent non-hit primes **$p = 3089$ and $p = 3119$** for $m \in \{-1, 0, 1, 2\}$!
   - **Prediction:** At `(s = 3, p = 3109)`, $v_{3109}(\Delta_1) \ge 2$ MUST hold UNIFORMLY for ALL $8$ values of $m$ (even exact $v_{3109} = 2$ for $m \ne 0$, and $v_{3109} \ge 3$ at $m = 0$!), whereas at controls `p = 3089, 3119`, $v_p(\Delta_1) = 1$ for $m \ne 0$!
2. **Exact Half-Sum Identity & Extended Prime Hunt (`5 <= p <= 15,000`):**
   - Verify the exact Sun/Tauraso half-sum identity $\sum_{k=1}^{(p-1)/2} \frac{\binom{2k}{k}}{k \cdot 4^k} \equiv 2 q_p(2) \pmod p$ (or exact sign/constant factor!) for ALL primes $5 \le p \le 1000$, hence proving $B_1(s, p) \equiv 8 q_p(2) - 4 \sum_{k=1}^{\lfloor p/s \rfloor} \frac{\binom{2k}{k}}{k \cdot 4^k} \pmod p$ for $s \in \{3, 4\}$!
   - Extend the fast mod-$p$ hunt for $B_1(3, p) \equiv 0 \pmod p$ and $B_1(4, p) \equiv 0 \pmod p$ across ALL primes **$5 \le p \le 15,000$** (`1,752` primes — super fast using incremental recurrence `t_k = t_{k-1} * (2k-1)/(2k) mod p` in $O(p)$ per prime, ~2-3 seconds total in Python!) and check `B_1 mod p^2` at every hit!
   - Also check `3109 mod 24`, `q_{3109}(2) mod 3109`, `q_{3109}(3) mod 3109`!
3. **Deliverables:**
   - Standalone verifier `verify_p3109_prediction.py` (ZERO floats, ZERO bare `assert`s) -> `P3109_PREDICTION_CERT.json`, `3× -I` parity PASS, `$HOME/.local/bin/aletheia audit-check .` PASS (clean any hidden dotfiles first!).
   - Write crisp `<= 15` line receipt to `./track1a_p3109_prediction_receipt.txt` AND `$HOME/Projects/expedition/scratch/track1a_p3109_prediction_receipt.txt`:
     - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
     - `P3109_DELTA1_VALUATIONS=...` (exact `v_3109` for all `8` values of `m`!),
     - `CONTROL_3089_3119_VALUATIONS=...`,
     - `PREDICTION_VERDICT=CONFIRMED_UNIFORM_LIFT_AT_3109` (or `FALSIFIED`),
     - `HALFSUM_TAURASO_IDENTITY=...`,
     - `S3_UNIFORM_PRIMES_LE_15000=...`, `S4_UNIFORM_PRIMES_LE_15000=...`.
