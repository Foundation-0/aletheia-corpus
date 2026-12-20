# Prepare Upstream Bug Report Issue & Fix PR for `google-deepmind/formal-conjectures` (`Wikipedia/ModularityConjecture.lean`)

**STRICT RULE:** Do NOT push to GitHub and do NOT run `gh issue create` or `gh pr create`! Stage locally, run all upstream checks & preflight, and write drafts for blinded audit + `apros` review first.

## Context
Formal Lean verification against `google-deepmind/formal-conjectures` `FormalConjectures/Wikipedia/ModularityConjecture.lean` proved that the current upstream statement `ModularityConjecture.modularityConjecture E` is **provably false for every elliptic curve `E : WeierstrassCurve ℚ` with `[E.IsElliptic]`**, because:
1. `qExpansion N` (instead of width-1 `qExpansion 1`) is used to extract `a_[n]f`; for every `N > 1`, periodicity `f(τ + 1) = f(τ)` forces the `1`-st coefficient of `qExpansion N` to be `0`, contradicting normalized `a_[1]f = 1`; and at `N = 1`, every weight-2 cusp form on `SL_2(ℤ)` is `0`!
2. Separately, `E.ap p` is defined directly on the raw `WeierstrassCurve ℚ` coefficients without passing to an integral / minimal model, so `E.ap 2` and `E.ap 3` change under isomorphic `ℚ`-rescaling of `E`!
Reference proof already verified on Mathlib `d13f23b`: `$HOME/Projects/expedition/scratch/portals/math0_pr291/ModularityObstruction.lean` and `PR291_MODULARITY_FE_REPORT.md`.

## Exact Tasks
1. **Upstream Reconnaissance & Collision Check:**
   - Check `google-deepmind/formal-conjectures` `CONTRIBUTING.md`, `README.md`, `.github/workflows/`, open issues, and open PRs (read-only via `gh api` / `gh issue list` / `gh pr list`) specifically for:
     (a) Any existing issue or PR mentioning `ModularityConjecture`, `qExpansion`, or `HasseWeil`!
     (b) Exact repository conventions (category tags, copyright headers, commit style, `FormalConjecturesUtil`, CI scripts, Mathlib toolchain version, whether `formal-conjectures` accepts statement-fix PRs and/or proof PRs referencing external repos vs Mathlib-only).
2. **Fresh Local Clone & Live-Toolchain Verification of the Refutation:**
   - Clone `https://github.com/google-deepmind/formal-conjectures.git` into `$HOME/Projects/expedition/scratch/pr_stage/pr_fc_modularity_bugfix/repo` (use `lake exe cache get` if fast & supported, OR check existing cached Mathlib/oleans on disk first so we don't waste bandwidth/RAM — check `MemAvailable >= 12 GiB`!).
   - Verify on `formal-conjectures`'s LIVE `main` (DO NOT commit the temporary refutation file to the fix branch — save it cleanly in `$HOME/Projects/expedition/scratch/portals/math0_pr291/fc_live_refutation_repro.lean`!) that the exact upstream `ModularityConjecture.modularityConjecture` compiles a self-contained Lean refutation `theorem refute_upstream (E : WeierstrassCurve ℚ) [E.IsElliptic] : ¬ ModularityConjecture.modularityConjecture E` with ONLY `[propext, Classical.choice, Quot.sound]`!
3. **Stage Clean Minimal Fix PR Branch (`fix/modularity-conjecture-qexpansion-width-one`):**
   - Inspect `FormalConjectures/Wikipedia/ModularityConjecture.lean` on live `main` completely.
   - Apply the cleanest, most idiomatic Mathlib/`formal-conjectures` fix:
     - Fix `qExpansion N` → `qExpansion 1` (using `h = 1` / width-1 cusp expansion at `∞` matching Mathlib's `CuspForm.qExpansion`),
     - Check whether `E.ap p` also needs a minimal/integral-model guard or `IsIntegral` hypothesis (or document cleanly in both the PR and issue whether fixing `ap` requires `WeierstrassCurve ℤ` / `IsIntegral` vs leaving `E : WeierstrassCurve ℚ` with a `p ∤ denom` / integral model condition so the statement is mathematically TRUE and invariant under isomorphism!).
     - Ensure `lake build FormalConjectures.Wikipedia.ModularityConjecture` succeeds with 0 warnings on the repo's exact toolchain (leaving `sorry` on `modularity_conjecture` per `formal-conjectures` open/solved-statement conventions, while proving any small sanity lemma / non-vacuity check that compiles cleanly!).
     - Check repo linters / CI checks (e.g. `FormalConjectures` style linters if present in `.github/workflows/`).
   - Commit cleanly on `fix/modularity-conjecture-qexpansion-width-one` as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (zero internal IDs, zero `/home/` paths, zero model/CLI names, zero `Co-Authored-By`).
4. **Draft Clean Technical Material for Issue + PR:**
   - Write factual technical draft notes to:
     - `$HOME/Projects/expedition/scratch/portals/math0_pr291/FC_MODULARITY_ISSUE_NOTES.md` (with the self-contained Lean reproducer `fc_live_refutation_repro.lean`, exact line numbers on live `main`, and both issues: `qExpansion N` refutation + `E.ap` `ℚ`-rescaling variance),
     - `$HOME/Projects/expedition/scratch/portals/math0_pr291/FC_MODULARITY_PR_NOTES.md` (exact diff summary, live build + linter receipts, `CONTRIBUTING.md` compliance).
   - Also run `$HOME/Projects/expedition/scripts/upstream_pr_preflight.py --repo google-deepmind/formal-conjectures --base main --repo-dir "$HOME/Projects/expedition/scratch/pr_stage/pr_fc_modularity_bugfix/repo" --head-ref fix/modularity-conjecture-qexpansion-width-one --json` to confirm ZERO open-PR collision!
5. **Write Receipt (`<=30` lines)** to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_FC_MODULARITY_PREP.md` with live `formal-conjectures` `main` SHA, collision check result, live refutation verification result (`#print axioms`), staged fix commit SHA, `lake build` + linter results, and `CONTRIBUTING.md` note on `HasseWeil.lean` proof PRs.
