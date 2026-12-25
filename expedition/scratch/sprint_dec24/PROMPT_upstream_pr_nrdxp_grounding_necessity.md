Open a clean, surgical, collegial 3rd-party upstream PR to `https://github.com/nrdxp/grounding-necessity` fixing the 2 verified documentation precision issues in `docs/paper.qmd`, strictly following **SOP-23** and **SOP-24 (`apros`)**. The PI has explicitly signed off on opening this 3rd-party PR.

### Mandatory Pre-Read (Do FIRST)
1. `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_grounding_necessity/FINDINGS.md`
2. `$HOME/Projects/expedition/scratch/sprint_dec24/NRDXP_GROUNDING_NECESSITY_RECEIPT.md` (read the exact section detailing the 2 `docs/paper.qmd` precision fixes at `:79`, `:214`, `:394`)
3. `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/clean-writing.md`

### Strict SOP-23 Checklist
0. **Check Prior Run First (ZERO Duplicate PRs):** A previous worker was cleanly stopped right near the end (`02:11 CST`). First run `gh pr list -R nrdxp/grounding-necessity --state all` and inspect `$HOME/Projects/expedition/scratch/sprint_dec24/nrdxp_upstream_pr_wt/`. If the PR was ALREADY opened cleanly by our account, verify its diff/blinded review/`apros` gate, update `UPSTREAM_PR_QUEUE.md`, and write `NRDXP_UPSTREAM_PR_RECEIPT.md` without opening a duplicate! Otherwise resume from any clean worktree/fork already prepared.
1. **ZERO GPU** (`CUDA_VISIBLE_DEVICES=""`). **DO NOT run heavy Lean builds** — we are editing ONLY documentation precision in `docs/paper.qmd` (verify exact Lean theorem signatures by reading the `.lean` source files directly!).
2. **Upstream Hygiene & Quarantine Check:**
   - Check `nrdxp/grounding-necessity` `main` HEAD, open PRs/issues (`gh pr list -R nrdxp/grounding-necessity`, `gh issue list -R nrdxp/grounding-necessity`), `LICENSE`, and `CONTRIBUTING.md` (if present). Verify neither precision fix has already been addressed on `main` or in an open PR.
   - Check whether rendered artifacts (e.g. `docs/paper.html`, `docs/paper.pdf`, etc.) are committed to the repo or built by CI (`git ls-files docs/`). Keep the diff minimal, clean, and strictly scoped to what the repo expects (do NOT introduce unrelated formatting churn!).
3. **Surgical Edit:**
   - Fork `nrdxp/grounding-necessity` cleanly via `gh repo fork --clone=false` (or check if a fork already exists under `ahrazzle`), clone into a clean subdir of your cwd, create a descriptive feature branch (e.g. `docs/clarify-context-bayes-and-persistence`), and apply ONLY the 2 exact precision clarifications in `docs/paper.qmd`:
     (a) Line ~214: align the exposition's certifiability / Bayes performance statement with the formal theorem (`Bridge.lean` / `GroundingBounds.lean`, full-input / given-context Bayes performance).
     (b) Lines ~79 & ~394: condition the persistence / closed-loop statement accurately on whether new external data entered the channel (matching the formal Markov / zero-conditional-MI hypothesis).
   - Double-check every word of the diff directly against the Lean 4 theorem statements in `Grounding/*.lean` so every single claim is 100% faithful to the author's own proofs and notation.
4. **Blinded Independent Review (`PASS` Required before Opening PR):**
   - Run an isolated, blinded review of `git diff` + the relevant `Grounding/*.lean` theorem slices using a non-Codex external CLI (e.g., `vibe` `mistral-large-4-0` or `commandcode` `hy4.1-flash` via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --read-only`, with ZERO model/vendor/internal labels in the prompt!).
   - Require an explicit `PASS` verifying: (i) both fixes are mathematically faithful to the Lean source, (ii) zero overclaiming or stylistic breakage, (iii) zero scope creep. Fix any valid comment before pushing.
5. **External Writing Gate (`apros` / `SOP-24`):**
   - Draft a concise, respectful, collegial PR title and body (following `apros`, acknowledging the clean Lean 4 formalization, clearly showing the 2 exact line-level alignments between `docs/paper.qmd` and the Lean theorems, zero self-promotion or unsolicited repo links).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <pr_body.md>` and require **`exit 0` (`0` errors, `0` warnings)**.
   - **ZERO** `/home/<user>` paths, **ZERO** internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`), **ZERO** model/CLI/vendor names, **ZERO** secrets, **ZERO** em dashes.
   - Include the mandatory closing disclosure footnote:
     `> Automated posting by agentic team with human oversight.`
6. **Open PR & Receipt (`<=30L`):**
   - Push branch to fork and open PR against `nrdxp/grounding-necessity` `main` via `gh pr create`.
   - Update `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with the live PR URL.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/NRDXP_UPSTREAM_PR_RECEIPT.md` (`<=30L`) with: live PR URL, commit SHA, exact diff summary, blinded review verdict, and `verify_apros_gate.py --dupes` exit status.
