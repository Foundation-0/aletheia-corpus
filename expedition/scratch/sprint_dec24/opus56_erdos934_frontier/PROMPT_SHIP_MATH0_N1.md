# Ship Honest N1 Revision of Erdős Problem 934 Proofs to `Foundation-0/math0`

You are revising and shipping the verified Erdős Problem 934 package from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_erdos934_frontier/` to `Foundation-0/math0` as a clean, honest **`N1`** contribution (incorporating every finding from the blinded cross-family audit in `BLINDED_AUDIT_ASTRA_R1.log` — do NOT mention model/vendor/CLI names or internal IDs in any repo file or PR text!).

## Mandatory Revisions Before Shipping
1. **Fix ALL 3 verifier defects in `verify_erdos934.py`** (keep ZERO floating-point literals in verification arithmetic, ZERO bare `assert`s, exact `fractions.Fraction` & `int` only):
   - Defect 1: Replace `INF = 10**9` in `pairwise` with `INF = n + t + 1` (for positive `n, t`), and add a negative test `pairwise(4, [(0,1), (2,3)], 1, 10**9 + 1) == False` (and disconnected check).
   - Defect 2: Upgrade `local_ok` so it checks BOTH admissibility/individual free-edge charges $F(xy)$ AND intermediate inequality steps in `(4)`, rejecting the audit counterexample `local_ok(6, [(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)], 4, 2) == False` (add this as an explicit negative control test!).
   - Defect 3: Add an explicit primality guard in the projective-plane builder (`is_prime(q)`) and explicitly document that the modular arithmetic builder covers prime orders $q$ (tested for $q \in \{2, 3\}$), not general prime powers.
2. **Honest `N1` Attribution & Scope Revision in `ERDOS934_FRONTIER_PROOFS.md` + `README.md`:**
   - Tag novelty strictly **`N1` (independent refinement & alternate proof, NOT first-priority global breakthrough)**.
   - Explicitly credit prior art verified during blinded audit:
     - **Global upper bound** $|E(G)| \le |E(T_{t,d})| + \frac{1}{2} d(d-1)^{t-1}$ appears explicitly on **page 9 of Cambie–Cames van Batenburg–Davies–Kang (CCJK22, arXiv:2103.11898)** immediately after Proposition 13 (and Claim 14 contains the normalized $\theta=1$ multiplicity inequality).
     - **Exact value $h_3(4) = 71$** already follows by combining **CCJK22 p. 9** with **KMP26** (arXiv:2608.03965), and was independently formalized/verified in **Bitter Lemma's Lean development (`github.com/bitterlemma/erdos-934`, Dec 2026)**.
     - **Strict asymptotic improvement $\limsup_{d\to\infty} h_t(d)/d^t < 3/2$** has an explicit quantitative December 2026 proof by **Cinna Davis** (`itsdavis.com/solved-conjectures/results/erdos-934-line-diameter/gap/`), giving $m \le \frac{3d^t}{2(1 + 4^{-(t-1)}/400)}$.
   - Clearly highlight the **two genuinely distinct verified contributions** of this note:
     1. The **arbitrary-root, degree-sensitive local bound** $m \le d_u R + (d + d_u/2)(d-1)^{t-1}$ (strictly tighter than the global bound whenever $\delta(G) < d$, achieved with equality by odd graph $O_4$ and odd cycles $C_{2t+1}$).
     2. An **independent, self-contained non-quantitative spectral 4th-moment / compactness proof** of $\limsup_{d\to\infty} h_t(d)/d^t < 3/2$ for all $t \ge 2$ (honestly noting it is non-explicit and does not improve Target A `253/225` or Target B `>1` for $t\ge 4$).
3. **Target Repo & Structure (`Foundation-0/math0`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` (use a temporary git worktree off latest `origin/main` on branch `feat/erdos934-local-bound-and-spectral-gap`, clean up worktree after push!).
   - Place files under a clean topic directory matching `math0` conventions (check existing `proofs/` or top-level folders in `math0` first, e.g. `erdos_934_local_bound/`).
   - Include: `README.md`, `ERDOS934_LOCAL_BOUND_AND_SPECTRAL_PROOF.md`, `verify_erdos934.py`, `SHA256SUMS`.
   - Zero `/home/`, `/Users/`, secrets, internal IDs (`SOP-*`, `LPI-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`), model/vendor names, `__pycache__`, or bare `assert`s.
4. **Verification Gates (ALL MANDATORY):**
   - Run `3x R4` on `verify_erdos934.py` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): all exit `0`, non-empty, zero stderr, identical stdout SHA-256 across all 3 runs.
   - Regenerate `SHA256SUMS` over all non-checksum files and verify `sha256sum -c SHA256SUMS` passes 100%.
   - **External writing (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first! Write PR title, PR body, `README.md`, and proof prose in Raz's plain, direct, mathematically exact voice (zero em-dashes, zero stock intros/AI cliches, British spelling where natural, include `> Automated posting by agentic team with human oversight.` once at the end of the PR body).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, the proof doc, AND the staged PR body (`0/0` PASS required before `gh pr create`!), then re-check the live PR body read-back via `gh pr view` (`0/0` PASS).
5. **Ship Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_erdos934_frontier/SHIP_RECEIPT.md` (`<=25` lines) containing: PR URL, commit SHA, `3x R4` SHA-256, `SHA256SUMS` count, verifier test counts (including both new audit negative controls), and live `apros --dupes --strict` `0/0` pass confirmation.
