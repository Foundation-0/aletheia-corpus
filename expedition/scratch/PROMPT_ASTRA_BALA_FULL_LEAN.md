[FRONTIER_SCIENCE / Palomar #8 Formalization Strike — Full Universal Bala Theorem B in Pure-Init Lean 4.36.0]
Hard constraints:
- PRIV=0, H4 (0 Claude), 0 chabi/ access, 0 internal IDs (`Track *`, `EXP-*`, `LPI-*`, `SOP-*`, `AUDIT-*`) or host paths (`[REDACTED_SECRET:unix_home_path]`) in Lean files.
- Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean/` (keep `scratch/track1a_aty_bala/` READ-ONLY).
- Lean toolchain: `leanprover/lean4:v4.36.0`, Pure-`Init` ONLY (ZERO Mathlib, `0` sorry, `0` warnings; target literally `[]` axioms on EVERY main theorem, or at most `[propext]` if unavoidable, and print `#print axioms` on EVERY public theorem!).
- Serialize all `lake build` & `leanchecker --fresh` invocations with `flock /tmp/lean_build.lock` (NEVER pass `-j 1` to Lean v4.36.0 `lake build`).

Primary Context:
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/08_bala_supercongruence_SPEC.md`
2. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/BalaSupercongruence.lean`
3. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/FINDINGS.md` (Theorem B proof & L205-220 missing formalization nodes).

Mission (finish within 19 minutes — push as far toward 100% end-to-end universal Pure-`Init` Lean 4.36.0 as cleanly possible with ZERO sorry and ZERO axioms!):
Target: Formalize the **full universally quantified sufficiency & necessity** of Theorem B (Bala's $v_{m,s}(n; c)$ supercongruence classification) in Pure-`Init` Lean `v4.36.0`:
  - Define $v_{m,s}(n; c)$ cleanly over $\mathbb{Z}$ (and $\mathbb{Q}$ for general $c = a/b$ via exact coprime numerator/denominator clearing — no Mathlib needed!).
  - **Milestone 1 (Core Sufficiency — HIGHEST VALUE!):** Prove in Pure-`Init` Lean `v4.36.0` (0 sorry, `[]` axioms) the FULL universal supercongruence for BOTH surviving families:
    1. $c = 0$: $\forall s \ge 1, m \in \mathbb{Z}, p \ge 5\text{ prime}, n, r \ge 1,\ p^{3r} \mid (v_{m,s}(np^r; 0) - v_{m,s}(np^{r-1}; 0))$ (trivial exact cancellation / exact evaluation).
    2. $c = -4,\ s = 1$: $\forall m \in \mathbb{Z}, p \ge 5\text{ prime}, n, r \ge 1,\ p^{3r} \mid (v_{m,1}(np^r; -4) - v_{m,1}(np^{r-1}; -4))$.
    3. $c = -4,\ s = 2$: $\forall m \in \mathbb{Z}, p \ge 5\text{ prime}, n, r \ge 1,\ p^{3r} \mid (v_{m,2}(np^r; -4) - v_{m,2}(np^{r-1}; -4))$.
    Specifically formalize the missing general nodes:
    - General reflected binomial/generating-function identity for all $m \in \mathbb{Z}, n \ge 1$ (including $M = -L$ negative-$m$ sign-flip!),
    - Nested half-block inverse-square sum $\sum_{j=1}^{(p-1)/2} j^{-2} \equiv 0 \pmod{p}$ and Wolstenholme/Jacobsthal valuation lifting $p^{3r}$ for all primes $p \ge 5$ and $r \ge 1$,
    - Exact $s=1$ and $s=2$ tower reductions with ALL hypotheses discharged (ZERO assumed hypotheses!).
  - **Milestone 2 (Necessity — Complete `iff` Classification!):** If time permits after Milestone 1 compiles with `0` sorry and `leanchecker --fresh RC=0`:
    - Prove necessity for $c \ne 0, -4$ (rational perturbation obstruction — explicit witness prime $p \ge 5$ or $r$ violating $p^{3r}$!) and for $c = -4, s \ge 3$ (explicit witness prime $p \ge 5$ using first-digit carry $q_k = \lfloor sk/p \rfloor$ + Bertrand's postulate or explicit prime witness construction!).
    - If Bertrand's postulate is too long for one 19-min Pure-`Init` pass, prove necessity for all $c \notin \{0, -4\}$ AND for $c = -4$ with $s \in \{3, 4\}$ (plus a clean conditional theorem taking any prime $p \in (s/2, s)$ for $s \ge 5$) and document honestly what remains!

Verification & Honesty Gate (MANDATORY):
1. Create a clean `lakefile.toml` + `lean-toolchain` (`leanprover/lean4:v4.36.0`) + `BalaUniversal.lean` (plus optional modular helper files if cleaner).
2. Run `flock /tmp/lean_build.lock lake build` (`0` errors, `0` warnings, `0` sorry).
3. Run `#print axioms` on EVERY main theorem and run `flock /tmp/lean_build.lock "$HOME/.local/bin/leanchecker" --fresh` (`RC=0`).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean/FINDINGS.md` (strict Law-4 honesty: exact list of universally proved theorems with discharged hypotheses, exact `#print axioms` output, and any remaining gap toward full `iff` Palomar `Challenge.lean`).
5. Write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bala_full_lean_receipt.txt`.
