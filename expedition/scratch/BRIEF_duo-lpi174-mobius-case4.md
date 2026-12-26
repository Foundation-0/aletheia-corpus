# LPI-174 Escalation: Stateful Neon (Local) ↔ GPT-6.3 Astra (Codex Cloud) Ping-Pong on Unilateral Case-4 Möbius Expansion + Staging `math0` PR

## Architecture (Obeys BOTH Pure-Neon Local + Cloud Codex Rules!)
- **You (Local):** `gemini-4-neon-xhigh` running locally with native Lean 4.36.0 (`$HOME/.local/bin/lean`, `$HOME/.local/bin/leanchecker`) and Python (`python3 -I -B`). Do NOT invoke any local non-Neon CLI!
- **Your Ping-Pong Partner (Remote Cloud ONLY):** GPT-6.3 Astra running REMOTELY on **Codex Cloud** (`codex exec --cloud --skip-git-repo-check -m gpt-6.3-astra` for Round 1, then `codex exec resume --cloud --skip-git-repo-check <THREAD_ID>` for Rounds 2–4 — NEVER pass `-c model_reasoning_effort` or `-m` on `resume`!).
- **CRITICAL Cloud SSE Stream Rule:** Codex Cloud drops idle SSE streams after ~3.5 minutes of silent generation! In EVERY prompt to your Cloud Astra partner, instruct: *"Keep each turn focused (<2 minutes to emit); if using Python, run quick checks and emit concise, razor-sharp mathematical steps + Lean sketches rather than 40KB essays."* Capture the `thread id:` from Round 1 stdout/log and log all turns verbatim in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/duo-lpi174-mobius-case4/DIALOGUE.md`.

## Escalated Hard Wall (From `neon-mobius-subspace`)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-mobius-subspace/FINDINGS.md`, `REPORT.md`, and `MobiusCrossRatioRigidity.lean` (plus `SharpIteratedExpansion.lean`, `StratifiedSubspaceDescent.lean`).
- `neon-mobius-subspace` ALREADY proved 35/35 Lean 4.36.0 theorems (`leanchecker -v` PASS, 604 exact-$\mathbb{Q}$ oracle checks):
  - Sharp iterated expansion $h - \frac{h(h-1)}{2(n+1)}$ (beating $h - \frac{(h-1)^2}{n+1}$ for all $h \ge 3$) & full $\mathrm{PGL}_2(F)$ bivariate expansion;
  - Stratified Subspace-Theorem descent, unconditional Browkin–Brzeziński slope-2 for all $K$ (zero exclusions), and Northcott finiteness ($N=5,6,8$; $(4,5,6,7)$);
  - Case-4 Möbius normal form $\phi_u(x) = (x+u)/(x+1)$, 4-point cross-ratio rigidity, 3-point pole recovery, two-step sharp expansion.
- **THE HARD WALL TO ATTACK TOGETHER:** Unilateral Case-4 Möbius expansion
  $$\max\bigl(|A \cdot A|,\; |\phi_u(A) \cdot \phi_u(A)|\bigr) \ge c\,|A|^{2 - \varepsilon}$$
  for $u \notin \{0, 1\}$ hit **3 kernel-verified T4 single-place obstructions** (`case4_two_branch_entropy_obstruction`, `case4_monomial_annulus_flattening` with $u = 2^{3k}, a \in [2^k, 2^{2k}]$, and `case4_exponential_quantile_rigidity`).

## Mission
### Phase 1 — 4-Round Live Neon ↔ Cloud-Astra Ping-Pong (Attacking the Unilateral Case-4 Wall)
Run 3–4 stateful rounds back-and-forth with Cloud Astra (`DIALOGUE.md`):
- **Round 1 (Neon -> Cloud Astra):** Present the exact 3 T4 single-place obstructions and ask: can we **break unilateral Case-4** by stepping outside single-place `SlopeClustering`? Concrete attack angles to stress-test:
  1. **Cross-Ratio / Projective-Invariance Energy or Ruzsa-Plünnecke / Elekes–Rónyai / Solymosi / Multiplicative-Energy Bridge:** Notice $\phi_u(a)\phi_u(b) = \phi_u(c)\phi_u(d)$ is a specific bilinear/cubic cross-ratio surface — does $E_\times(A)$ and $E_\times(\phi_u(A))$ simultaneously being large force a forbidden algebraic incidence / Elekes–Szabó degeneracy over $\mathbb{C}$ / $\mathbb{R}$ / number fields (or does `h`-fold product $\max(|A^h|, |\phi_u(A)^h|)$ / $|A \cdot A| \cdot |\phi_u(A) \cdot \phi_u(A)|$ already break the $2$-branch entropy obstruction)?
  2. **Multi-Place / Global Height Escape:** `case4_monomial_annulus_flattening` requires $u \gg \max(A)^2$ at ONE place — over a number field $K$, by the product formula / Weil height, can you simultaneously flatten at all places, or can we prove an **exact multi-place / bounded-parameter ($u$ fixed, $|A| \to \infty$) unilateral Case-4 expansion theorem** (notice: $u = 2^{3k}$ depends on $|A|$! What if $u$ is fixed and $|A| \to \infty$? Does the annulus obstruction collapse?!)
  3. **Exact Dichotomy / Sharp Unilateral Theorem:** Either prove **unilateral Case-4 for fixed $u$ (or $k$-fold products / additive-multiplicative hybrid / cross-ratio rigidity)** in Lean 4.36.0, OR prove an **exact tight impossibility / classification theorem** showing every finite obstruction family!
- **Rounds 2–4:** Falsify each other's candidate leaps immediately with exact-$\mathbb{Q}$ Python counterexamples BEFORE formalizing; converge on the strongest 100%-true new theorem(s)!
- **Local Verification:** Formalize the new breakthrough module `UnilateralMobiusCase4.lean` in Lean 4.36.0 (`lean -DwarningAsError=true`, `leanchecker -v`, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, `0` forbidden tokens) + exact-$\mathbb{Q}$ Python `3× R4` oracle (`0` bare asserts).

### Phase 2 — Stage Complete Clean `Foundation-0/math0` PR (Do NOT Push)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing public prose!
- Clone `Foundation-0/math0` (`--depth 1`) to `/tmp/pr_math0_mobius_subspace`, branch `feat/sharp-iterated-expansion-stratified-subspace-descent`.
- Place ALL 3 already-verified modules from `neon-mobius-subspace` PLUS your newly proved `UnilateralMobiusCase4.lean` (if verified!) + combined `oracle.py` + `NOTICE` (Apache-2.0 attribution to `lsernau/abc-lean`) + `apros`-voiced `README.md` under `studies/sharp-expansion-subspace-descent/`.
- Verify EVERY `.lean` file in `/tmp/pr_math0_mobius_subspace/studies/sharp-expansion-subspace-descent/` with `lean -DwarningAsError=true` and `leanchecker -v`, and `3× R4` on the oracle.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/duo-lpi174-mobius-case4/PR_BODY.md` and `HEADLINER_ENTRIES.json` (in `apros` prose, zero `[REDACTED_SECRET:unix_home_path]`, zero `LPI-`/`SOP-`/`duo-`/`neon`/`astra`/`codex`, zero `Co-Authored-By`).
- Run a leak grep across the entire staged directory + PR body + JSON. Commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT push.

### Phase 3 — Finish Protocol (SOP-17)
- Write compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/duo-lpi174-mobius-case4/FINDINGS.md` (`<=30L`, verbatim claims, round count, `leanchecker -v` receipt, `3× R4` receipt, SHA-256 hashes, branch & commit SHA).
- Call `post_message` (`<=8L`/`<=1500B` `[done]` with `FINDINGS.md` path + SHA-256 + verdict + commit SHA) AND `swarm_wait` in the same final turn.
