You are performing a BLINDED, independent mathematical, symbolic, and formal verification audit of the research package in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/`.

STRICT BLINDING & HYGIENE RULES:
- Treat EVERY claim skeptically. Assume subtle gaps, unstated hypotheses, or overclaims may exist until you verify them directly from source files and independent computation.
- Do NOT mention any AI model, vendor, tier, CLI, or agent names anywhere in your audit report.
- Do NOT include host paths (`[REDACTED_SECRET:unix_home_path]`) in your audit report (use relative paths like `track1a_cm_asd/FINDINGS.md`).
- Do NOT modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/`.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` for any Python commands; place any temporary independent probe scripts in `/var/tmp/`.

SCOPE TO AUDIT:
1. Read `scratch/track1a_cm_asd/FINDINGS.md`, `CmAsdCore.lean`, `lean.log`, `replay.log`, and the verifiers (`verify_asd.py`, `verify_bridge.py`, `verify_locus.py`, `probe_inert_digit.py`).
2. Check mathematical proof soundness of all three main claims in `FINDINGS.md`:
   - **Theorem 1 ($s \in \{3, 4\}$ All-$r$ Genus-1 CM Modular ASD):** $\Delta_r - p a_p(E_s)\Delta_{r-1} + p^3 \Delta_{r-2} \equiv 0 \pmod{p^{2r-1}}$ for all $m \in \mathbb{Z}$, $n \ge 1$, $p \ge 5$ prime, $r \ge 2$ ($\Delta_0 = 0$), and sharpness at $p = m = 13, n = 5$ (orders `3, 5, 7, 9`).
     - Specifically check edge cases: $m = 0$, $p \mid m$, $p \mid n$, negative $m$, inert primes ($a_p = 0$), and every step of the algebraic bridge ($F$ factorization, $PF = -4y$, $H_\alpha(0) = -\log(4^{p-1})/p$ constant term, reduction `(4)`, $U(h)$ continuity).
   - **Theorem 2 ($s = 6$ Split Jacobian & Euler Product):** Equal-trace quadratic congruence and general Euler-product congruence mod $p^{2r-2}$ for $r \ge 4$, sharp at $p = 7, s = 6, m = -1, n = 1, r = 4$ (order `6`, no common quadratic trace at $p=7$).
   - **Theorem 3 (Exact $p = 5$ $\mathbb{Q}_5$-Locus):** For all $c \in \mathbb{Q}_5$, all $s, R \ge 1$, centers are $0$ and (only for $s \le 2$) $-4 \pmod{5^{R+2}}$.
3. Run your own fast (`< 25s`) independent Python verification script in `/var/tmp/blind_eu_cm_asd_check.py` testing:
   - Edge cases ($m = 0$, $p \mid n$, negative $m$, inert primes $p=5, 11$ for $s=3$ and $p=7, 11$ for $s=4$, sharpness at $p=m=13, n=5$ and $p=7, s=6, m=-1, n=1$, and $p=5$ locus boundary for $s=1..6$).
   - Independent check of the new empirical conjecture in `probe_inert_digit.py` (`vp(Q_0 Delta_r) = floor(5r/2) - 2` at inert primes and `Q_a^(2) Q_a^(1) Delta_r >= 3r - 4`) — verify whether it holds cleanly and confirm it is honestly labeled as an empirical conjecture rather than a proved theorem!
4. Check Lean 4 formalization scope & integrity:
   - Inspect `CmAsdCore.lean` and `lean.log` (and verify `/var/tmp/qwen_cm_asd_checker.out` or run `flock /tmp/lean_build.lock` `leanchecker --fresh` if quick `< 15s`; verify `0` `sorry`, `0` `axiom`, `0` warnings).
   - State with surgical precision WHICH algebraic identities are formally verified in `CmAsdCore.lean` (`7 []` + `5 [propext]`, e.g., `poisson` over `Nat` vs full formal-series $PF=-4y$) vs WHICH theorems are proved in prose + verified numerically (`2,090` cases) vs WHICH remain open.
5. Check code hygiene (`0` bare `assert`s in Python verifiers, SHA-256 checksums match `replay.log`).

DELIVERABLES:
1. Write the complete blinded audit report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md`
   Include:
   - **Overall Verdict:** `PASS`, `PASS_WITH_MINOR_NOTES`, or `FAIL`
   - **BLOCKING issues** (exact file/line/equation, or explicit `NONE`)
   - **MINOR / SCOPE NOTES** (exact items to tighten before Paper v3 or Palomar submission)
   - **Independent Probe Results** (exact edge-case numbers & pass/fail table)
   - **Exact Lean vs. Prose vs. Open Boundary Table**
   - **Honest Novelty & Scope Rating (`N0`/`N1`/`N2`)**
2. Write a compact (`<= 14` lines) summary receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/vibe_blind_audit_cm_asd_receipt.txt`
