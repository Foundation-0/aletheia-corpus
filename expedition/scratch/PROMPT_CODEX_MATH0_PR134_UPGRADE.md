# Task: Append SOP-27 Why-Peel Breakthroughs & `FUTURE_BACK_UNLOCKS.md` onto Live `Foundation-0/math0` PR #134

**Scope:** Pure mathematics (`0` `lake build`s). Push a fast-forward follow-up commit onto existing branch `studies/riesz-simplex-open-questions` (PR #134 on `Foundation-0/math0`) adding the newly verified exact-Q Why-Peel breakthroughs + verifier + `FUTURE_BACK_UNLOCKS.md`, and update `README.md` + `SHA256SUMS` + PR #134 body!

## 1. Source Artifacts (Read & Copy Cleanly)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/SOP27_WHY_PEEL_RIESZ_SIMPLEX.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/verify_sop27_riesz_unlocks.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/SOP27_RIESZ_UNLOCKS_CERT.json`

## 2. Clone Existing PR Branch (HTTPS in `$HOME/.cache/aletheia-work/`)
- Clone `https://github.com/Foundation-0/math0.git` (`-b studies/riesz-simplex-open-questions --depth 20`) into `$HOME/.cache/aletheia-work/math0_riesz_pr134_upgrade`.
- Work inside `studies/riesz-simplex-open-questions/`.

## 3. Add / Update Files (Scrub ALL Internal IDs & `/home/` Paths!)
1. `verify_riesz_simplex_unlocks.py` + `RIESZ_SIMPLEX_UNLOCKS_CERT.json` — copied from `verify_sop27_riesz_unlocks.py` & `SOP27_RIESZ_UNLOCKS_CERT.json`, scrubbed of any `/home/` paths or internal `SOP27` strings/filenames so it runs cleanly in CWD with zero external dependencies (or `~/.venvs/aletheia-gpu` if `mpmath`/SymPy is needed; document exact interpreter cleanly).
2. `DEEP_ANALYSIS_AND_GENERALIZATIONS.md` — clean public version of `SOP27_WHY_PEEL_RIESZ_SIMPLEX.md` scrubbed completely of ALL internal IDs (`SOP-*`, `LPI-*`, `U-1..U-5`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `kaizen`, `swarm`, `aletheia-corpus`, `/home/` paths). Keep EVERY mathematical theorem, proof, exact rational witness, falsifier, and honest `OPEN` boundary intact!
3. `FUTURE_BACK_UNLOCKS.md` — concise persisted roadmap of downstream formalization & research targets (`Foundation-0/point-charges`, `Foundation-0/math0`, `Foundation-0/quotient-lp-bounds`, `Foundation-0/incentre-lattices`).
4. Update `README.md` (preserving `apros` voice — read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!) to add a crisp section covering the 4 new exact breakthroughs:
   - **Universal $\beta^* \equiv 1/3$ $(-1/3)$-convexity of $|M_r''|$ across ALL $r \in (-1, 3/2)$** (single 3-term exact SOS extending log-convexity to attractive Riesz, log mean, repulsive Riesz, and convex $L_r$ norms, plus two-way Proof 1 vs Proof 2 separation).
   - **Isotropic cubic-jet splitting beating $N-1$ planar minima:** Pure exact-$\mathbb{Q}$ Krawczyk proof that $N=5$ planar Coulomb charges admit **5** strict minima ($M_2(5) \ge 5 > N-1$; `Tri+center` 3 minima for all $\alpha>0$, `Tet+center` 4 in 3D, $N=7 \to 9$) + exact Fiber-Deficit Obstruction (`32.045 > 3.170`).
   - **Anti-Conformal Incenter Theorem & universal $\alpha \to 0^+$ Open Q5 proof:** For EVERY triangle, $\partial_p S_{\mathrm{aniso}}(I) = 0$, $\partial_{\bar p} S_{\mathrm{aniso}}(I) = -\Omega / r_{\mathrm{in}}$, $\det DS_I = -1/r_{\mathrm{in}}^2$, proving the exact 3-cusped deltoid for every triangle as $\alpha \to 0^+$; unified with higher-D isotropy (codim $(D-2)(D+1)/2$, Super-Harmonic No-Minimum Gap $\alpha_{\mathrm{crit}} > (D-2)/2$, and a **new 3D isotropic center distinct from the incenter** $\lambda_0 = (\sqrt{13}-3)/2$ vs $\sqrt{3}/(3+\sqrt{3})$).
   - **All 9 `flat_boxes.json` anomalies solved (`120/120` have 3 companions via $D_{2d}$ cubic-jet wall) + 4D Regular 4-Simplex 10-Companion Theorem** ($D=4, N=5, \alpha=1$: 10 exact edge-midpoint companions, $9t^3-6t^2+13t-3=0, \Delta=-57375<0$, forcing flat origin index $+6$).
5. Regenerate `SHA256SUMS` covering all files in `studies/riesz-simplex-open-questions/` (excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS`.

## 4. Verification Gates (ALL MUST PASS)
- Run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on ALL 3 verifiers (`verify_formulas_and_bridges.py`, `verify_openq3_q5_exact.py`, `verify_riesz_simplex_unlocks.py`).
- Run `sha256sum -c SHA256SUMS`.
- Run `$HOME/.local/bin/aletheia audit-check --safety-scan studies/riesz-simplex-open-questions/` (`0` leaks, `0` bare `assert`s, `0` `/home/` paths, `0` internal IDs, `PYCACHE=0`).

## 5. Commit, Push & Update PR #134
- Commit fast-forward on `studies/riesz-simplex-open-questions` (author Ahraz Arifuddin, NO `Co-Authored-By` trailer).
- Push to `origin studies/riesz-simplex-open-questions`.
- Post a concise `apros` update comment on PR #134 (`gh pr comment 134 --repo Foundation-0/math0 --body-file - <<'EOF'`) summarizing the 4 added exact breakthroughs.
- Clean `$HOME/.cache/aletheia-work/math0_riesz_pr134_upgrade` if permitted (otherwise note `WORKTREE_CLEANED=NO`).

## 6. Receipt (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_riesz_pr134_upgrade_receipt.txt`, <=14 lines)
Include: `STATUS`, `PR_URL`, `COMMIT_SHA`, `VERIFY_3X_I`, `SHA256SUMS`, `AUDIT_CHECK`, `PR_COMMENT_URL`, `WORKTREE_CLEANED`.
