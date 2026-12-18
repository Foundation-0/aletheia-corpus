# Packaging brief: one Erdős problem folder for Foundation-0/math0 (batch 2)

You are packaging ONE Erdős problem's partial-progress work into a self-contained folder
for a public math repository. Another agent does each of the other five problems; a
coordinator handles git, the top-level README, the PR and the tracker. Do NOT run any
git command, and do not touch anything outside your target folder.

## Paths
- Source material (read-only): [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_NNN/
  and .../full_solve_NNN_astra/, plus receipts [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_NNN_receipt.txt
  and [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_NNN_astra_receipt.txt (may be absent). Read the REPORT/PROOF
  files and receipts first. Where the two passes disagree, trust what you can re-verify.
- Target (write here only): [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_batch2/math0/studies/erdos-open-progress-2/erdos_NNN/
- Shared Lean env (already present, do not edit): studies/erdos-open-progress-2/lean-env (Lean 4.36.0, Mathlib v4.36.0).
  A prebuilt Mathlib for that toolchain lives at
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/worktrees/upstream_lean-stochastic-thermodynamics (use
  `cd that_dir && lake env printenv LEAN_PATH` and pass it via LEAN_PATH; do not build Mathlib).
  Lean files that import only core Lean may instead ship their own lakefile/toolchain like batch 1's erdos_44/lean.
  If a Lean file only compiles under a different toolchain (e.g. v4.33.1 formal-conjectures cache at
  ~/.cache/l2s-stage/open-math-agents/.oma/formal-conjectures via `lake env lean <file>`), port it to 4.36.0 if
  cheap; otherwise pin its own toolchain/lakefile in its folder and say so.
- Template to imitate (already-published batch 1, read 1–2 of these first):
  [REDACTED_SECRET:unix_home_path]/Projects/math0-erdos-batch1/studies/erdos-open-progress/erdos_44/ (README.md, replay.sh, lean/README.md)
  and .../erdos_677/README.md and .../erdos_273/README.md.

## Folder contents
- README.md in batch 1's shape: `# Erdős #NNN`, a status line (`Open · 18 December 2026`), exact question quoted
  from erdosproblems.com/NNN (+ formal-conjectures link if one exists), main results (tables fine), how the
  arguments work, what remains, verification table (each check → scope, controls count), problem record and prior
  work with credit to prior authors (cite forum posts/papers named in the sources), "No claim of priority is made."
  Use $...$ math. Link only files that exist in the folder.
- Proof notes (Markdown) carrying the actual arguments, curated from the source REPORT/notes. Rewrite them into
  clean mathematical prose. Do not just dump the raw reports.
- Verifier scripts, small certificates/data, and saved logs. A `replay.sh` that runs every fast Python checker under
  `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, compares output byte-for-byte (cmp), runs an
  AST source audit (no bare `assert`, no float literals / float() / complex in exact cores; allow-list any
  justified exception explicitly), fails if any .pyc exists, prints `MODE_PARITY=3/3` and `PYCACHE=0`, and with
  `--lean` checks the Lean files. Fix any checker that uses bare `assert` (replace with explicit raise) or floats
  in exact cores. Run replay.sh yourself and save logs under logs/.
- Long searches (minutes+) and C/C++ programs: include source + saved output + a README explaining how to rerun;
  they don't need to run in replay.sh.
- Lean: include only files with 0 `sorry`/`admit`, no custom `axiom`, and `#print axioms` showing only
  propext / Classical.choice / Quot.sound (subset is fine). Compile them yourself (-DwarningAsError=true if feasible)
  and save the build log. Drop or exclude any Lean file that fails this.

## Hard hygiene (the coordinator will grep and reject leaks)
- No host paths ([REDACTED_SECRET:unix_home_path], ~/.cache, "shahid"), no internal IDs (SOP-, LPI-, EXP-, Track S, CS-, AUDIT-, KG-,
  "Wave 1", "Wave 2", "full_solve", "portal", "strike", "receipt"), no model/vendor/tool names (claude, codex, astra,
  gemini, devin, qwen, openai, anthropic, gpt, llm, "agent"), including in code comments, logs and filenames.
  Scrub saved logs too (rerun after renaming rather than sed-editing numbers).
- No __pycache__, .pyc, .lake/, build dirs, binaries/executables, nothing >5 MB. Prefer total folder <~5 MB; omit
  regenerable large outputs and record their sha256 in OMITTED.sha256 with a regenerate script (batch 1 pattern).
- Exclude scraped copies of third-party pages (html dumps, prior_art mirrors, "prior_agents") — link instead.
- Do not claim the problem solved. Keep every qualifier. Do not inflate. If a claim in the coordinator's summary
  below is not supported by the sources or fails re-verification, leave it out and report the discrepancy.

## Prose
Before writing README/notes read [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md and
[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md and use the composed research register: normal
capitalization, information-dense sentences that carry the argument, no stock intros, no signpost sentences,
no slogans, British/international spelling acceptable, no em-dash-heavy marketing tone. Match batch 1's READMEs.

## Your final reply (to the coordinator, ≤40 lines)
1. HEADLINE: 1–3 sentences of the strongest verified results with exact numbers (this goes into the top-level
   README table and the tracker issue — make it accurate and self-contained, $math$ ok).
2. Lean files included (path relative to erdos_NNN/) + one-line content each + toolchain used + axioms result.
3. R4-verified scripts (names) and control counts; replay.sh result.
4. Anything from the summary below that you could not confirm or deliberately left out, and why.
5. Folder size and file count.
