# External Upstream PR & Submission Pipeline: Erdős Problem #811 (`Foundation-0/math0#277`)

You are posting our verified, unconditional solve of **Erdős Problem #811** (Axenovich–Clemen Rainbow Cliques Conjecture for all $q \ge 4$, plus all 5 `erdos_811.variants.*` statements) from `Foundation-0/math0#277` (`feat/erdos-811-rainbow-cliques-conjecture`, commit `fc7d7b24`) to:
1. **`google-deepmind/formal-conjectures`** (Pull Request), AND
2. **`plasma-ai/erdos`** (following its exact `CONTRIBUTING.md` / issue-first submission format!).

PI has explicitly cleared posting these external submissions with the **`apros`** skill.

## Step 0 — Mandatory Reading (`apros` + Source Material + Collision Check)
1. **MANDATORY (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` IN FULL before writing ANY external title, PR body, issue body, or code comment!
   - Match composed research prose in Raz's voice: start with an actual proposition (zero stock introductions, zero generic summaries, zero symmetrical slogans, zero self-assessed fidelity scores), carry connected arguments cleanly, preserve British spelling where natural (`colouring`, `characterisation`, `generalisation`, etc.), keep uncertainty/scope exact, and follow PI's established convention for AI disclosure: say **"AI"** (never vendor/model/CLI names!). Never include `"Human review ... remains pending"`.
2. Inspect our verified proof source:
   - `$HOME/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/FINDINGS.md`
   - `gh pr view 277 --repo Foundation-0/math0 --json title,headRefName,headRefOid,files` (and clone `Foundation-0/math0` branch `feat/erdos-811-rainbow-cliques-conjecture` shallowly into `$HOME/Projects/expedition/scratch/pr_stage/ext_erdos811_src/` to inspect the exact Lean files).
3. **Collision & Policy Audit (BOTH Repos):**
   - On `google-deepmind/formal-conjectures`:
     - Check `CONTRIBUTING.md`, `.github/PULL_REQUEST_TEMPLATE.md` (if any), and recent commits/open PRs mentioning `811` (`gh pr list --repo google-deepmind/formal-conjectures --search "811" --state all --limit 20`, plus `git log -n 5 -- FormalConjectures/ErdosProblems/811.lean`).
     - If someone ALREADY merged a full unconditional proof of `erdos_811.variants.cliques_conjecture`, STOP for `formal-conjectures` and record the exact commit/PR in your receipt instead of opening a duplicate PR!
   - On `plasma-ai/erdos`:
     - Check `README.md`, `CONTRIBUTING.md`, existing issues `#76–#80` (our previous submissions by `ahrazzle`!), and search open/closed issues & PRs for `811` (`gh issue list --repo plasma-ai/erdos --search "811" --state all --limit 20`, `gh pr list --repo plasma-ai/erdos --search "811" --state all --limit 20`).
     - Follow `plasma-ai/erdos`'s exact submission channel (issue-first if that is their workflow, matching the format of `#76` while applying `apros`!).

## Step 1 — Build & Verify the `google-deepmind/formal-conjectures` PR
1. Stage inside `$HOME/Projects/expedition/scratch/pr_stage/ext_fc_erdos811/` (NEVER `/tmp`!). Sync fork `ahrazzle/formal-conjectures` to `google-deepmind/formal-conjectures` `main` (create fork via `gh repo fork google-deepmind/formal-conjectures --clone=false` if it doesn't exist yet), clone shallowly, and create a clean branch `feat/erdos-811-rainbow-cliques`.
2. Inspect `google-deepmind/formal-conjectures`'s exact `lean-toolchain`, `lakefile.toml`/`lakefile.lean`, `FormalConjectures/ErdosProblems/811.lean`, and recent merged proof PRs (e.g., how solved Erdős problems are structured, what helper files / `FormalConjectures/ErdosProblems/811/...` or inline lemmas are preferred, Apache-2.0 header, `@[category research solved, AMS ...]`, `answer(True)` / exact theorem types!).
   - **CRITICAL:** Do NOT alter the canonical statement types in `FormalConjectures/ErdosProblems/811.lean` unless required by `formal-conjectures`'s own convention (e.g., changing `sorry` to `True`/`False` inside `answer(...)` and updating `category research open` -> `category research solved`!). Preserve exact upstream theorem signatures verbatim!
3. Port our `Foundation-0/math0#277` unconditional proof cleanly to `formal-conjectures`'s Lean + Mathlib toolchain.
4. Run `lake exe cache get` (if Mathlib cache is needed and fast, or check existing `~/.elan` / cached build) and `lake build FormalConjectures.ErdosProblems.811` (and any new helper modules). Verify:
   - **ZERO `sorry`**, **ZERO `admit`**, **ZERO custom axioms** (`#print axioms` shows ONLY standard `[propext, Classical.choice, Quot.sound]` or subset — remove any temporary `#print axioms` check before committing!).
   - **ZERO warnings** and passes any repo linter/style script (`scripts/` in `formal-conjectures`).
5. **Strict Hygiene Audit (`SOP-23` + `SOP-24`):**
   - Run `rg` across ALL added/modified files + PR body for: `/home/`, `shahid`, `LPI-`, `SOP-`, `EXP-`, `CS-`, `KG-`, `pp1`, `pp2`, `Track S`, `AUDIT-`, `Aletheia`, `Antigravity`, `Neon`, `Astra`, `Opus`, `Claude`, `Mistral`, `Gemini`, `DeepSeek`, `Codex`, `OpenAI`, `Anthropic`, `Co-Authored-By`, `.olean`, `.lake`. MUST return **0 hits**!
   - Commit with author & committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (zero `Co-Authored-By`).
   - Draft the PR title & body applying **`apros`** (composed research prose, direct proposition, concise, faithful to the mathematics, linking to `Foundation-0/math0#277` for the standalone Pure-`Init` Lean 4.36.0 & exact verifier artifact if helpful and clean).
6. Push branch `feat/erdos-811-rainbow-cliques` to `ahrazzle/formal-conjectures` and open the PR against `google-deepmind/formal-conjectures` `main` using `gh pr create`! Verify the live PR URL returns HTTP 200 and zero merge conflicts.

## Step 2 — Submit Erdős #811 to `plasma-ai/erdos`
1. Match `plasma-ai/erdos`'s exact submission convention (check `#76` and `CONTRIBUTING.md`).
2. Draft the issue/PR in Raz's voice (`apros`), zero internal IDs / zero model-vendor-CLI names / zero `/home/` paths, referencing both `Foundation-0/math0#277` (standalone Pure-`Init` Lean 4.36.0 proof + exact Python verifier) and our newly opened `google-deepmind/formal-conjectures` PR URL!
3. Submit via `gh issue create` (or `gh pr create` if repo expects PRs) and verify the live URL.

## Step 3 — Cleanup & Compact Receipt
1. Delete `$HOME/Projects/expedition/scratch/pr_stage/ext_fc_erdos811/` and `$HOME/Projects/expedition/scratch/pr_stage/ext_erdos811_src/` after confirming all pushed branches & live URLs.
2. Append a concise row to `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` recording the live URLs.
3. Write a concise `<= 30`-line receipt to `$HOME/Projects/expedition/scratch/ext_pr_erdos811/RECEIPT.md` with:
   - Exact live URL(s) (`google-deepmind/formal-conjectures` PR URL, `plasma-ai/erdos` issue/PR URL)
   - Lean build & axiom verification summary (zero `sorry`, exact axioms, toolchain version)
   - Hygiene audit (`0` leaks) and `apros` verification summary
   - Cleanup confirmation.
