You are the main fixer (`Claude Opus 5.5`) for `facebookresearch/atlas-lean#59231` (`feat/erdos-367-935-393-from-abc`) in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`.

Peer reviewer #1 (`Mistral 5 Flash`) returned `VERDICT: PASS`. Peer reviewer #2 (`Codex GPT-6.3 Astra`) verified all proofs and repository checks cleanly, and returned `VERDICT: CHANGES_REQUESTED` with TWO surgical source-credit docstring fixes plus concise draft clarifications. Read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REVIEW_W21_ATLAS_59231_ASTRA.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59231_REPLY.md`

### Required Fixes (DO NOT push yet — Astra will re-verify before push!)
1. **Fix Blocking Item 1 (`ErdosPowerfulBlocksFromAbc.lean:52-54,253-262` and `DRAFT_ATLAS_59231_REPLY.md:17`):**
   - Limit the de Weger and van de Woestijne `(not read; unverified)` credit strictly to the $r=2$ / two-consecutive-factors cases cited in pinned `935.lean:63-65` and `367.lean:206-209`, and explicitly state that the general $r$-full inequality $B_r(N)^{r-1} \operatorname{rad}(N)^r \le N^r$ is derived here.
2. **Fix Blocking Item 2 (`ErdosFactorialWidthFromAbc.lean:165-175`):**
   - State the polynomial restriction from pinned `393.lean:171-174` (fixed $P \in \mathbb{Z}[x]$ of degree at least 2, since $P(x)=x$ has infinitely many solutions) and distinguish the width corollary noted on erdosproblems.com from the endpoint proof derived here.
3. **Apply all 4 Non-blocking draft precision edits in `DRAFT_ATLAS_59231_REPLY.md`:**
   - Lines 5, 15, 53: distinguish the product of powerful parts (#367) from the powerful part of a product (#935), require at least two distinct positive factors (#393), acknowledge the adapted elementary proofs at `ErdosFactorialWidthFromAbc.lean:121-147`, and restrict the pinned SHA claim to adapted material.
   - Line 30: accurately report the `16` direct `KFull` importers built (14 pre-existing production modules + `ErdosPowerfulBlocksFromAbc` + `KFull` test).
   - Line 31: accurately report the public theorem/lemma counts (`14` public theorem declarations across the two Erdős modules + `#print axioms` on all 14 — run `#print axioms` on ALL 14 public theorems + the 4 helper lemmas if quick so the check is 100% comprehensive!).
   - Lines 49, 53: accurately state that `AbcGap.lean` uses `habc.finite` while the Erdős module docstrings explain equivalence.
   - Keep `0` em dashes, `0` Meta CLA mentions (NEVER mention CLA!), `0` internal IDs, `0` `/home/` paths!
4. **Amend/commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-wt-59231`** using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Keep `AbcConjecture.lean`, `chan2023powerful.bib`, `granville2002abc.bib` untouched and byte-identical to `#59229` and `#59233`!
5. **Re-verify ALL checks AFTER the final edit:**
   - `lake build MathlibExt.NumberTheory.ErdosPowerfulBlocksFromAbc MathlibExt.NumberTheory.ErdosFactorialWidthFromAbc` (confirm `0` errors/warnings!)
   - `#print axioms` covering all public theorems in both Erdős modules + the 4 core lemmas
   - `scripts/check.sh preflight` (unset `GIT_AUTHOR_*` / `GIT_COMMITTER_*` during preflight so git-identity tests pass cleanly!)
   - `scripts/graph/fragments.py check --base upstream/main`
   - `scripts/checks/check_quoted_passages.py --enforce` (if present)
   - `scripts/checks/check_public_references.py` with the final PR title and body
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59231_REPLY.md` (`rc=0`, `0` err/warn, `0` em dashes!)
   - `cmp` / `sha256sum` confirming shared files match `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229` and `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59233`.
   - **DO NOT push yet!**

Write a concise update report (`<= 35` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59231_FIX2.md`
with exact local HEAD SHA, all command exit codes, and verification receipts.
