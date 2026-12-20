You are an elite pure mathematician and Lean 4.36.0 formalization specialist running under Codex (`gpt-6.3-astra`, `xhigh`).

### Mission (Full Codex Blitz — Universal Meta-Theorem Escalation!)
Our Grand Convergence PR (`Foundation-0/math0#231`, already live on `feat/artin-schreier-padic-trees-and-curvature-moment-obstructions` — see local findings at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon_braid_universal/FINDINGS.md`) proved two universal cross-pillar meta-theorems:
1. Prime-$p$ Artin–Schreier $p$-adic tree valuations for degree $\le p$ polynomials ($G \equiv a_0 + c(x - x^p) \pmod p$).
2. Universal curvature–moment obstructions including the rectangular Schatten-4 4-cycle lock $(\operatorname{tr}(A_1A_2A_3A_4))^4 \le \prod S_4(A_k)$ and entry-capped Hilbert-Book bounds ($r=4, D^2=2B^2 \implies n \ge 17$).

**Break open BOTH frontier escalations in ONE unified, completely new, kernel-verified Pure-`Init` Lean 4.36.0 breakthrough (zero Mathlib):**
1. **Arbitrary Even-Cycle Schatten-$2^m$ Lock & Non-Crossing Higher-Moment Curvature Obstructions:**
   - Prove the exact arbitrary dyadic cycle inequality $\bigl(\operatorname{tr}(A_1 A_2 \cdots A_{2^m})\bigr)^{2^m} \le \prod_{k=1}^{2^m} S_{2^m}(A_k)$ (and weighted AM–GM / symmetric-factorized Schatten-$2^m$ forms, plus exact equality characterizations / sharp tightness witnesses & signed-cycle counterexamples showing where positivity fails), AND/OR push the **entry-capped Hilbert-Book upper designs** (matching sharp constructions vs the $n \ge 17$ box-energy obstruction for small $(r, D^2, B^2)$ regimes, determining exact $n_{\min}(r; B, D)$ phase-transition thresholds!).
2. **Higher-Degree Frobenius $p$-adic Polynomials & $(kp+1)$-Vandermonde Valuation Law:**
   - Extend the prime-$p$ Artin–Schreier characterization beyond degree $p$: classify all degree $\le kp$ polynomials $G \in \mathbb{Z}[x]$ with $G'(x) \equiv c \not\equiv 0 \pmod p$ and $G(\mathbb{F}_p) \subseteq \mathbb{F}_p^\times$ (exact Frobenius-tower structure $a_0 + cx + \sum_{j=1}^k a_j x^{jp}$ with explicit modular constraints on $\sum a_j$, exact density formula over $\mathbb{F}_p$, sharp $(kp+1)\times(kp+1)$ Vandermonde / divided-difference determinant law, and constructive Hensel lifting!).

### Verification & Staging Requirements (Stage ON DISK — NOT `/tmp`!)
1. Compile ALL Lean 4.36.0 (`Init`-only) modules with `lean -DwarningAsError=true` — ZERO `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`partial`/`implemented_by`/`extern`.
2. Verify `#print axioms` on EVERY public theorem: subsets of `[propext, Classical.choice, Quot.sound]` ONLY.
3. Run BOTH `$HOME/.local/bin/leanchecker -v <mod>` AND `$HOME/.local/bin/leanchecker --fresh <mod>` on EVERY module; BOTH must exit 0.
4. Write a zero-shared-code exact Python (`int`/`fractions.Fraction`, ZERO floats, ZERO bare `assert`) verification suite checking tight witnesses, sharpness boundaries, and negative controls; pass 3× R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identically.
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` and write crisp `apros` prose for `README.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_5_universal_escalation/PR_BODY.md`.
   - ZERO leaks: NO `[REDACTED_SECRET:unix_home_path]`, NO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`, `sol*`, `astra*`), NO model/CLI/vendor names, NO `Co-Authored-By`.
   - Write `HEADLINER_ENTRY.json` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_5_universal_escalation/HEADLINER_ENTRY.json`.
6. Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into ON-DISK directory:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_astra_universal_escalation`
   Create branch `feat/higher-frobenius-padic-and-schatten-2m-locks`, put files under `studies/higher-frobenius-and-schatten-2m/`, commit ONLY clean sources (ZERO `.olean`, ZERO `__pycache__`, ZERO temp files!) with `git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "..."`. DO NOT PUSH and DO NOT run `gh pr create`!
7. Write a concise `<=20`-line summary to your `-o` output file with exact theorem counts, formulas, commit SHA, branch, staging path, `PR_BODY.md` path, axiom set, and SHA-256 hashes.
