[FRONTIER_SCIENCE / Track 1A Wave 2 — Prove or Falsify All-r Genus-1 CM Modular ASD Theorem (s in {3,4}) + Exact p=5 Locus Theorem]
Hard constraints:
- PRIV=0, H4 (0 Claude), 0 chabi/ access, Law 3 zero-shared-code exact arithmetic + negative controls, Law 4 honest scope (NEVER overclaim conjectural as proved!).
- Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/` (keep `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/` READ-ONLY except referencing its verified facts).
- Serialize any Lean builds with `flock /tmp/lean_build.lock` (do NOT pass `-j 1` to Lean v4.36.0 `lake build`).

Primary Context (read these exact sections first):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/WHY_PEEL_AND_UNLOCKS.md` (Section on $s \in \{3,4\}$ CM modular ASD $\Delta_r - p a_p(E_s)\Delta_{r-1} + p^3\Delta_{r-2} \equiv 0 \pmod{p^{2r-1}}$, $s=6$ split Jacobian, and 4 Ramanujan-Sato elliptic families).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/ASTRA_SELF_METAREFLECTION.md` (Section on `192/192` CM ASD replay, new $p=5$ base-class derivation modulo $5^{R+2}$, and the 4 falsifiable open questions).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/verify_genus1_asd_s34.py`.

Mission (finish within 18 minutes):
1. **Target 1 (FLAGSHIP): Settle the All-$r$ Genus-1 CM Modular ASD Conjecture for $s \in \{3, 4\}$ (`N2` candidate):**
   - For $v_{m,s}(n; -4)$ and $\Delta_r(m,n,p,s) := v_{m,s}(n p^r; -4) - v_{m,s}(n p^{r-1}; -4)$:
     $$\Delta_r - p\,a_p(E_s)\,\Delta_{r-1} + p^3\,\Delta_{r-2} \equiv 0 \pmod{p^{2r-1}} \qquad (r \ge 2,\ p \ge 5)$$
     with $E_3: y^2 = x^3 + 1$ ($f_3 = \eta(6\tau)^4$, weight 2 level 36) and $E_4: y^2 = x^3 - x$ ($f_4 = \eta(4\tau)^2\eta(8\tau)^2$, weight 2 level 32).
   - FIRST test aggressively for potential counterexamples at deeper $r \in \{3, 4, 5\}$, $n > 1$, $m \in \{-3..3\}$ (including $p \mid m$, $p \nmid m$, inert primes $a_p = 0$ vs split primes $a_p \ne 0$, and $p=5,7,11,13,17,19$) AND check exact optimal modulus ($p^{2r-1}$ vs $p^{2r}$ vs $p^{3r-2}$ when $a_p=0$ or $p \mid m$!).
   - THEN either:
     (a) **PROVE IT RIGOROUSLY FOR ALL $r \ge 2$** (e.g. via $p$-adic formal group / Honda–Atkin–Swinnerton-Dyer theorem on the differential $du / \sqrt{1 - 4u^s}$ or Jacobi/Gross–Koblitz/Dwork Frobenius lifting on $W^2 = u^s - \lambda$, checking every hypothesis: does it hold for ALL $m \in \mathbb{Z}$, ALL $n \ge 1$, ALL $p \ge 5$, or only specific $(m, n, p)$?), OR
     (b) **REPORT THE MINIMAL COUNTEREXAMPLE + EXACT REPAIRED THEOREM STATEMENT** (Law 3!).
   - Also check the **exact $s=6$ genus-2 split Jacobian** recurrence ($J(W^2=u^6-1) \sim E_3(+1) \times E_3(-1)$) and verify whether a 3-term or 5-term Euler-factor ASD recurrence governs $s=6$!
2. **Target 2: Complete & Verify the Exact $p=5$ Base-Class Derivation Modulo $5^{R+2}$** (from your meta-reflection) — write out the clean complete proof AND exact independent Python verifier (`3x -I` byte-identical, 0 bare asserts).
3. **Target 3: Prior-Art & Pure-Init Lean 4.36.0 Core:**
   - Do an honest Law-4 prior-art boundary check (Costers, Atkin–Swinnerton-Dyer, Li–Long–Tu, Osburn–Sahu–Straub, Sun, Bala — distinguish known ASD frameworks from what is genuinely new here for $v_{m,s}(n; -4)$!).
   - Formalize the exact algebraic core identities of Target 1 & Target 2 in Pure-Init Lean 4.36.0 (`CmAsdCore.lean`, `0` sorry, `0` warnings, `#print axioms` literally `[]` where feasible, `leanchecker --fresh RC=0`).
4. **Deliverables:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md` (complete proofs, exact theorem/counterexample scopes, prior-art table, exact replay commands, Lean axiom receipts).
   - Standalone zero-shared-code exact Python verifier(s) verified across `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts).
   - Lean 4.36.0 core verified with `lake build` + `$HOME/.local/bin/leanchecker --fresh`.
   - Concise <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd_receipt.txt`.
