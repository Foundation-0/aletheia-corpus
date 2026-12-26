# Task: Verify Statement Fidelity & Submit Our Verified Erdős Solves to `plasma-ai/erdos`

The PI has explicitly authorised submitting our verified Erdős solves to `plasma-ai/erdos` (at the invitation of `plasma-ai`).
Follow EVERY rule in `plasma-ai/erdos`'s `CONTRIBUTING.md`, `AGENTS.md`, and `docs/`, PLUS our own voice/honesty rules (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`).

## Step 1 — Fork & Clone `plasma-ai/erdos` Locally and Read Exact Conventions
1. Fork `plasma-ai/erdos` (if not already forked under `ahrazzle`) and clone into:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/repo`
   Make sure `upstream` points to `https://github.com/plasma-ai/erdos.git` and `origin` points to `ahrazzle/erdos`.
2. Read `CONTRIBUTING.md`, `AGENTS.md`, any `docs/` rules on claim pages, and inspect 2 recently merged external claim PRs (especially `gh pr view 72 -R plasma-ai/erdos` and 1–2 recent open claim issues/PRs) so we match their EXACT conventions, frontmatter schema, `status` (`pending` vs `accepted` — NEVER self-mark `accepted` unless maintainers do!), `evidence`, `Attribution` section, and PR body format!
3. Check if `uv` is installed and verify `uv run --no-sync erdos gate --strict` (or `uv run erdos gate --strict`) works cleanly on `main` before editing anything.

## Step 2 — Strict Statement-Fidelity Audit (ZERO Overclaiming!)
For EACH of our 5 `abc-lean`-backed Erdős closures (`E0936`, `E0364`, `E0367`, `E0935`, `E0393`) AND our standalone partial/structural Lean results (`E0195`, `E0600`, `E0616`, `E0644`):
1. Read the EXACT `wiki/problems/<subject>/E<nnnn>/_index.md` in `plasma-ai/erdos`.
2. Compare word-for-word against our actual Lean 4 theorem statements (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/` and `gh pr view 190 -R Foundation-0/math0` + `gh pr diff 190 -R Foundation-0/math0 --name-only`, plus `atlas-lean#59229`, `#59231`, `formal-conjectures#10793/#10794/#10795`).
3. Classify STRICTLY honestly:
   - **`scope: full` (`claim: proved`):** ONLY if our Lean theorem proves EVERY part of the exact Bloom statement on `E<nnnn>/_index.md`! (For example, check whether `E0936` asks for BOTH $2^n \pm 1$ AND $n! \pm 1$ — confirm both are proved! Check whether `E0367` asks for $k$ fixed vs arbitrary, `E0935` asks for $Q_2$ vs $Q_k$, `E0393` exact statement, `E0364` exact statement!)
   - **`scope: partial`:** If our Lean theorem proves a strict sub-case, conditional form, or partial bound (e.g., if `E0367`/`E0935`/`E0195`/`E0600`/`E0616`/`E0644` are partial rather than full solves!).
   - Be 100% transparent about the **dependency on `lsernau/abc-lean`** (`Theorems.abc`, pinned commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`) AND note BOTH the **conditional form** (`abc` hypothesis in pure Mathlib, zero external axioms!) and the **unconditional instantiation** via `lsernau/abc-lean` (`[propext, Classical.choice, Quot.sound]`, pending independent human audit of `lsernau/abc-lean`).

## Step 3 — Submit Clean Per-Problem Claim PRs (One Topic Per PR, `erdos gate --strict` Passing!)
Follow `plasma-ai/erdos` rules strictly:
- **One problem per PR** (branch from `upstream/main`, e.g., `claim/e0936-abc-formalization`, `claim/e0364-abc-formalization`, etc.) — OR if `CONTRIBUTING.md` specifies opening an issue first or batching related claims, follow `CONTRIBUTING.md` to the letter!
- Start with our **verified full solves** among `{E0936, E0364, E0367, E0935, E0393}` (skip any that don't cleanly match or are already claimed/solved!). Only submit `partial` claims if `plasma-ai/erdos` explicitly accepts partial-progress claim pages (check `CONTRIBUTING.md` first — if `plasma-ai/erdos` only wants full-solve claims or specific partial formats, respect their rules strictly!).
- For each submitted problem:
  1. Write `wiki/problems/<subject>/E<nnnn>/claims/2026_12_18_foundation0.md` (matching exact frontmatter & sections: **Claim.**, **Depends on.**, **Acceptance.** [leave honest pending-review note], **Attribution.** [explicitly crediting AI assistance + Foundation-0 + `lsernau/abc-lean`!]).
  2. Run the repo's generator command (`uv run --no-sync erdos problem-claims --write --problem E<nnnn>` or whatever `CONTRIBUTING.md` specifies — NEVER hand-edit generated files!).
  3. Run `uv run --no-sync erdos gate --strict` (and any reflint / license-audit checks in `CONTRIBUTING.md`) and confirm **exit code 0**!
  4. Apply `apros` prose hygiene: **0 internal IDs** (`LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `Strike`, `Astra`, `Mistral`, `Aletheia`), **0 local `/home/` paths**, **0 copyrighted text copied verbatim** (own words + Bloom quote only if permitted).
  5. Push branch to `origin` (`ahrazzle/erdos`) and open a clean PR against `plasma-ai/erdos:main` with their exact `## What changed` / `## Why` / `## Checks` PR template!

## Output Summary
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/SUMMARY_PLASMA_SUBMIT.md` (**strictly `<=35 lines`**):
- Exact `CONTRIBUTING.md` rules verified (`status`, partial-claim policy, `erdos gate --strict` exit code).
- Statement-fidelity verdict table for `E0936`, `E0364`, `E0367`, `E0935`, `E0393` (and `E0195/600/616/644`).
- Exact list of opened `plasma-ai/erdos` PR URLs (or issues, if required first), commit SHAs, and gate-pass receipts.
- Any remaining items skipped or needing Raz's decision (e.g., `E0361` coordination with `plasma-ai/erdos-361`).
