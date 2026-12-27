# Task: Ship Verified Study PR to `[REDACTED_SECRET:private_org_ref]`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/deliverable/`
- Contents: 27 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (28 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Base branch: `main`
- New branch: `study/stochastic-algebraic-coupling`
- Target path inside repo: `studies/stochastic-algebraic-coupling/`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13
   gh repo clone [REDACTED_SECRET:private_org_ref] [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13/repo -- --depth 1
   ```
2. Check out a new branch `study/stochastic-algebraic-coupling` from `main`.
3. Copy all 28 files (preserving subdirectories `lean/HybridAlgebra/` and `lean/HybridAlgebra/Suite/`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/deliverable/` into `studies/stochastic-algebraic-coupling/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/stochastic-algebraic-coupling/`.
4. Inside `studies/stochastic-algebraic-coupling/`, verify:
   - `sha256sum -c SHA256SUMS` -> **27/27 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20`), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `STOCHASTIC_ALGEBRAIC_COUPLING_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/stochastic-algebraic-coupling && git commit -m "Add exact invariants beside mixing Markov chains study"`) and push branch `study/stochastic-algebraic-coupling` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - State the verified pure-mathematics facts concisely:
     - 425 named `Init`-only Lean 4.37.1 theorems (278 theory, 147 certificate theorems across 15 modules), built without warnings, passing fresh-kernel replay and independent `#print axioms` audit (`propext`, `Classical.choice`, `Quot.sound` only).
     - Exact-rational Python certificate checker and 3-mode replay parity: 37/37 genuine certificates accepted, 70/70 tampered rejected across all 30 structured fault tags, 29/29 malformed inputs refused, with all 107 verdicts recomputed by the Lean kernel.
     - Four coupled pillars:
       1. Dobrushin mixing erasure (distance after $L$ steps at most $\alpha^L$ times start distance, sharp; every readout has error at least $1 - \alpha^L > 0$; exact separation survives forever if and only if power $n(n-1)/2$ still has $\alpha = 1$; exact label preservation iff labels move by permutation; witness $(4/5)^6 = 4096/15625$).
       2. Series vs split-stream product coupling (series coupling loses exactness every step; product coupling keeps zero drift on the algebraic fiber, matches the free marginal entry by entry under a quiet guard, and fades later interference as $\alpha^m$).
       3. Abelian and non-abelian ($S_3$) cycle holonomy and frustration packing (potential exists iff every closed walk or fundamental cycle is trivial; contradictions have closed-walk witnesses of at most $n$ steps, tight; $k$ edge-disjoint frustrated cycles force at least $k$ violations, tight for every nontrivial group and $k$, with fractional-weight LP tightening on $K_4$ giving $2 = \min$ vs disjoint $1$, and $K_5$ giving $10/3$ vs $\min = 4$).
       4. Zero-error interface communication lower bounds (fewer messages than distinct rows must fail even with two-sided randomness; equality and disjointness require exact $2^k$ one-way messages; connectivity on $k+2$ vertices requires at least $2^k$).
     - Honest scope and novelty accounting: individual classical theorems (including fooling sets) are N0; the unified `Init`-only formalization and tested certificate suite are N1; no N2 claim; interface bounds are scoped to zero error.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13/PR_BODY.md --dupes --strict` and fix any failure/warning until `0 failures, 0 warnings`.
8. Open the PR on `[REDACTED_SECRET:private_org_ref]` targeting `main`:
   ```bash
   gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/stochastic-algebraic-coupling --title "Add exact invariants beside mixing Markov chains study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13/PR_BODY.md
   ```
9. Live read-back check: fetch the live PR body via `gh pr view <NUM> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13/PR_BODY_LIVE.md` and run `verify_apros_gate.py --dupes --strict` on it (`0 failures, 0 warnings`).
10. Wait for GitHub Actions / CI checks on the PR (`gh pr checks <NUM> --repo [REDACTED_SECRET:private_org_ref] --watch`) and record the exact status of every check.
11. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13` cleanly so no temp clone remains.
12. Write the compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v13_stochastic_algebraic_coupling/NANO_SHIP_V13_RECEIPT.md` containing:
    - PR URL & number
    - Head branch & commit SHA
    - Target folder & file count + `sha256sum -c SHA256SUMS` result (`27/27 OK`)
    - `verify_apros_gate.py` results (staged files + draft body + live read-back)
    - Live CI check table (every check name and conclusion)
    - Confirmation that `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v13` was removed and source deliverable untouched.
