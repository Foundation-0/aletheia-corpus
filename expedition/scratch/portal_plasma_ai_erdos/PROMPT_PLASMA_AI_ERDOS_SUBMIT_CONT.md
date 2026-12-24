# Task (Continuation): Fast Statement-Fidelity Check & Submit Erdős Solves to `plasma-ai/erdos`

**FAST START — DO NOT RE-CLONE OR RE-READ EVERYTHING!**
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/repo` is ALREADY cloned (`origin` = `ahrazzle/erdos`, `upstream` = `plasma-ai/erdos`, on `main`).
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly for voice/hygiene (0 internal IDs `LPI-/SOP-/Strike/Astra/Mistral/Aletheia`, 0 `/home/` paths).

## Step 1 — 30-Second Convention & Tooling Check (1–2 batched bash calls!)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/repo`:
1. Check `CONTRIBUTING.md` (specifically how external claim submissions work: direct PR with `status: pending` vs issue-first, exact filename, required frontmatter fields, and required generator/gate commands).
2. Read ONE existing claim page (`find wiki/problems -path '*/claims/*.md' | head -n 5`) AND check `gh pr view 72 -R plasma-ai/erdos --json title,body,files`.
3. Test `uv run --no-sync erdos gate --strict` (or `uv run erdos gate --strict` if `.venv` needs sync) on `main`. Note exact working command.

## Step 2 — Exact Statement-Fidelity Check on Our 5 `abc`-Backed Closures (1 batched bash call!)
Locate and inspect ONLY the 5 target problem pages:
`E0936`, `E0364`, `E0367`, `E0935`, `E0393`
(`find wiki/problems -type f -name '_index.md' | grep -E 'E0(936|364|367|935|393)'`).
Compare each Bloom statement directly against our compiled Lean theorem signatures in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/` (search `find [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean -name '*Erdos*.lean' -o -name '*936*.lean' -o -name '*364*.lean' -o -name '*367*.lean' -o -name '*935*.lean' -o -name '*393*.lean'`)
- And note the live public GitHub links already open on `Foundation-0/math0#190` (`https://github.com/Foundation-0/math0/pull/190`), `facebookresearch/atlas-lean#59229` & `#59231`, `google-deepmind/formal-conjectures#10793/#10794/#10795`, and pinned upstream `lsernau/abc-lean` commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`.
Classify STRICTLY honestly (`scope: full` ONLY when every part of Bloom's statement is proved; `scope: partial` otherwise — NEVER overclaim!). State transparently both the conditional form (pure Mathlib given `abc`) and the unconditional instantiation via `lsernau/abc-lean` (`[propext, Classical.choice, Quot.sound]`, pending independent audit of `lsernau/abc-lean`).

## Step 3 — Submit Clean Per-Problem Claim PRs (or Issues if `CONTRIBUTING.md` Requires Issue-First!)
For EACH verified match among `{E0936, E0364, E0367, E0935, E0393}` (skip any that already has a claim or fails fidelity):
1. `git checkout -B claim/e<nnnn>-abc-formalization upstream/main`
2. Create `wiki/problems/<subject>/E<nnnn>/claims/2026_12_18_foundation0.md` following the EXACT frontmatter & sections (`Claim.`, `Depends on.`, `Acceptance.`, `Attribution.` — explicitly naming AI assistance + `Foundation-0` + `lsernau/abc-lean` per `CONTRIBUTING.md`, using `status: pending`, `evidence: [formalized]`, `apros` prose, 0 internal IDs, 0 `/home/` paths).
3. Run the generator (`uv run --no-sync erdos problem-claims --write --problem E<nnnn>`) and gate (`uv run --no-sync erdos gate --strict`) — confirm **exit code 0**!
4. Commit cleanly, `git push -u origin claim/e<nnnn>-abc-formalization`, and open a clean PR against `plasma-ai/erdos:main` (`gh pr create -R plasma-ai/erdos --base main --head ahrazzle:claim/e<nnnn>-abc-formalization ...`) matching their PR template (`## What changed` / `## Why` / `## Checks`).
5. Return to `main` (`git checkout main`) before the next problem.
**Time-budget rule:** Move swiftly! Batch reads, skip unnecessary exploration, and make sure EVERY opened PR passes `erdos gate --strict`! If `plasma-ai/erdos` `CONTRIBUTING.md` strictly says external contributors should open a claim issue first (instead of a PR), open the exact clean claim issue(s) per `CONTRIBUTING.md` instead and record the URLs.

## Step 4 — Write `SUMMARY_PLASMA_SUBMIT.md` (`<=35 lines`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_plasma_ai_erdos/SUMMARY_PLASMA_SUBMIT.md`:
- `CONTRIBUTING.md` rule confirmed (PR vs issue-first, exact `erdos gate --strict` verdict).
- Statement-fidelity table (`E0936`, `E0364`, `E0367`, `E0935`, `E0393`: `full`/`partial`, exact theorem).
- Exact URLs + commit SHAs of every PR (or issue) opened on `plasma-ai/erdos`.
- Next candidates (`E0195`, `E0600`, `E0616`, `E0644`, `E0361` coordination note).
