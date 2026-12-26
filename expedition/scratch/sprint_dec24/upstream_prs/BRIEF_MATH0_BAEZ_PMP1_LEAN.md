# Brief: Pure-Init Lean 4 Formalization PR to Foundation-0/math0 — Baez PMP1 Finite-Level Positivity & Obstruction Certificates (gpt-6.3-astra)

STRICT CONSTRAINTS:
- 100% pure mathematics (analytic/algebraic number theory, finite-field zeta functions, polynomial moment obstructions).
- Do NOT run `git push` or `gh pr create` yet — prepare the verified worktree, pure-`Init` Lean 4.36.0 proofs, `lake build` + `leanchecker --fresh` RC=0 receipts, `#print axioms` audit, and `apros`-gated `PR_BODY.md` locally for coordinator inspection and shipping.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting `README.md` and `PR_BODY.md`.
- ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, standard Lean axioms ONLY (`propext`, `Quot.sound`, `Classical.choice` — prefer constructive `[]`/`propext`/`Quot.sound` where possible!).

SOURCE MATERIAL:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/FINDINGS_ASTRA.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/ASTRA_BAEZ_PMP1_ANALYSIS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/astra_pmp1_exact.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_baez_pmp1/sanity_pmp1.py`

WORKTREE SETUP:
- Base repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`
- Fetch `origin/main` cleanly and create isolated worktree:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_baez_pmp1_lean`
  on branch `feat/weil-gram-positivity-and-moment-obstructions`.
- Place the new package cleanly under `results/weil-gram-positivity/` matching the exact structure and Lean 4.36.0 pure-`Init` style of `results/looped-circuit-exact/` (commit `19530c7d` / `origin/main`).

FOUR NON-VACUOUS PURE-INIT THEOREM MODULES TO PROVE:
1. **`WeilGram.lean` — Finite-Field Weil-Gram Positivity & Quartic Schur-Pivot Certificate:**
   - Formalize the exact integer Weil-Gram quadratic form $G(q, a, b)$ for reciprocal quartic L-polynomials ($1 - a T + b T^2 - q a T^3 + q^2 T^4$) and the elliptic $2\times 2$ Weil-Gram matrix $M_{ij} = q^{\min(i,j)}(q^{|i-j|} + 1 - N_{|i-j|})$:
     - Prove the exact elliptic identity: for $v = (a, -2)$, $v^\top M v = 2(4p - a^2)$ (so $M \succeq 0 \implies a^2 \le 4p$, i.e. the Hasse-Weil RH bound!).
     - Prove the exact genus-2 quartic Schur-complement witness at $(q, a, b) = (3, 2, 0)$: its leading $3\times 3$ block is strictly positive definite (all 3 leading principal minors $> 0$), YET the full $4\times 4$ Gram matrix has $\det G = -84672$, exact Schur pivot $-84672/1344 = -63 < 0$, and explicit integer vector $v = (-4, 0, 0, 1)$ satisfies $v^\top G v = -36 < 0$ (certifying why truncated $3\times 3$ positivity gives false positives!).
     - Prove a positive pure-curve acceptance certificate (e.g., an exact rank-2 squared-Frobenius / pure genus-2 witness where all principal minors / integer LDL^T pivots are $\ge 0$).
2. **`MomentCutoffObstruction.lean` — Unbounded-Degree Moment-Cutoff Impossibility Theorem:**
   - Formalize Newton power sums of the reciprocal family $P_{m,c}(X) = X^{2m} - c X^m + q^m$ for arbitrary $m \ge 2$ and $q \ge 1$:
     - Prove that $P_{m,0}$ (pure: all roots have $|z|^2 = q$) and $P_{m, 2q^m + 1}$ (impure: has real root $> \sqrt{q}$ since $P_{m, 2q^m+1}(q) = -q^{2m} < 0$ or at $r = q^{1/2}$ / exact integer scaling!) have **identical first $m-1$ Newton power sums** ($s_1 = \dots = s_{m-1} = 0$), while differing at degree $m$ ($s_m = 0$ vs $s_m = m(2q^m + 1)$) and flipping root purity!
     - Conclude cleanly: no fixed initial cutoff $K$ of Newton power sums / leading Gram minors can separate pure from impure reciprocal polynomials across arbitrary degree $2m > 2K$.
3. **`CircleZeta.lean` — Affine Circle Point Count & Quadratic Character Periodicity:**
   - Formalize exact point counting on $x^2 + y^2 \equiv 1 \pmod p$ for primes $p$:
     - Prove constructively (via rational stereographic parametrization $t \mapsto ((1-t^2)/(1+t^2), 2t/(1+t^2))$ over $\mathbb{Z}/p\mathbb{Z}$ or exact bijection!) that for every odd prime $p$:
       - if $p \equiv 1 \pmod 4$ (where $-1$ is a square mod $p$), $|C(\mathbb{F}_p)| = p - 1$;
       - if $p \equiv 3 \pmod 4$ (where $-1$ is a non-square mod $p$), $|C(\mathbb{F}_p)| = p + 1$;
       - and for $p = 2$, $|C(\mathbb{F}_2)| = 2 = p - \chi_{-4}(2)$!
     - Thus $|C(\mathbb{F}_p)| = p - \chi_{-4}(p)$ for ALL primes $p$, explaining in pure `Init` why the affine circle's Serre zeta is $\zeta(s-1)/L(s, \chi_{-4})$ (putting $L(s,\chi_{-4})$ zeros as *poles* on $\operatorname{Re}(s)=1/2$!).
4. **`SimpleOrDoubleSlack.lean` — Exact Multiplicity-Histogram Slack Identity & Sharp `2099/2500` Bound:**
   - Formalize finite lists of positive integer multiplicities $m_i \ge 1$:
     - Prove the exact integer slack identity:
       $$3 N - M_2 - 2 L = \sum_{i : m_i = 2} 2 \text{?}$$
       (WAIT: verify the exact identity from `ASTRA_BAEZ_PMP1_ANALYSIS.md` §6.1 / `FINDINGS_ASTRA.md`! Specifically, if $L$ = count of simple zeros ($m_i = 1$) and $M_2 = \sum m_i$ (or $\sum m_i^2$? CHECK §6.1 carefully!), prove the exact cross-multiplied rational inequality $L/N \ge (3 - c)/2$ when $M_2/N \le c$, the exact lone-double slack contribution of `2`, and the sharp witness $(n_1 = 6297, n_3 = 401)$ achieving `2099/2500` at $c = 1651/1250$!)
     - Also optionally include `PadicAdditivityObstruction.lean` (Astra's exact `(0, p, 2p)` Smith-exponent `(0, 1, 2)` vs pairwise-sum `(3, 3)` obstruction modulo $p$ and $p^2$ if fast and clean!).

VERIFICATION GATE (ALL REQUIRED):
1. `lake build` exits 0 with ZERO warnings.
2. `lake env "$HOME/.local/bin/leanchecker" --fresh WeilGramPositivity` exits 0!
3. `AxiomAudit.lean` `#print axioms` shows ONLY standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice` — zero custom axioms, zero `sorry`, zero `native_decide`).
4. `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes` exits 0 with 0 warnings on BOTH `results/weil-gram-positivity/README.md` AND `PR_BODY.md` (plain language, zero em-dashes, zero internal IDs, zero `/home/` paths, ending `PR_BODY.md` with `> Automated posting by agentic team with human oversight.`).
5. Commit cleanly on `feat/weil-gram-positivity-and-moment-obstructions` (do NOT push) and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_baez_pmp1_lean/FINDINGS.md` (`<=30L`) with commit SHA, theorem list, `#print axioms` output, `lake build` + `leanchecker --fresh` RC=0 receipts, and SHA-256 hashes.
