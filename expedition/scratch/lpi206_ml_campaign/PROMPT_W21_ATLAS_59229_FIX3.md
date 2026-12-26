You are the main fixer (`Mistral 5 Flash`) for `facebookresearch/atlas-lean#59229` (`feat/erdos-936-977-364-from-abc`) in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`.

Peer reviewer #1 (`Claude Opus 5.5`) returned `VERDICT: PASS` in Round 2. Peer reviewer #2 (`Codex GPT-6.3 Astra`) verified all proofs and checks and requested three surgical fixes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REVIEW_W21_ATLAS_59229_ASTRA.md`. Read it and apply all three cleanly (do NOT push yet):

### Required Fixes
1. **PR Title (`DRAFT_ATLAS_59229_REPLY.md:1`):**
   Change proposed title to:
   `Proposed title: Derive powerful-number finiteness (#936, #364) and factorial prime-factor growth (#977 variant) from abc`
   (Also keep the draft prose accurate to reflect the new `AbcConjecture` test module in Checks, `0` em dashes, `0` Meta CLA mentions, `0` internal IDs, `0` `/home/` paths!)
2. **Remove undated open-status sentence (`library/MathlibExt/NumberTheory/AbcConjecture.lean:27`):**
   Change lines 27-29 from:
   `The abc conjecture of Masser and Oesterlé is open. This file states three of its usual forms`
   `as propositions, so that conditional results can assume the conjecture as a hypothesis, and`
   `proves that the three are equivalent:`
   to:
   `This file states three standard forms of the abc conjecture as propositions, so that`
   `conditional results can assume the conjecture as a hypothesis, and proves that the three are`
   `equivalent:`
   (We will copy this exact file verbatim into `#59231` and `#59233` immediately after your build passes so all three remain byte-identical!)
   Also apply Astra's non-blocking locator refinement at `ErdosPowerfulFromAbc.lean:233` (add Murty and Wong Theorem 5 `#page=4` if clean and passes `check_public_references.py`).
3. **Add focused test module `library/tests/MathlibExtTest/NumberTheory/AbcConjecture.lean`:**
   Inspect an existing test file like `library/tests/MathlibExtTest/NumberTheory/KFull.lean` for exact copyright header, `module` / `import` conventions, and formatting.
   Write concise, focused examples testing the three reusable predicates (`AbcConjecture`, `AbcConjectureNat`, `AbcConjectureFinite`) exercising:
   - the signed zero case (`a = 0` or `b = 0` or `c = 0` / sign handling),
   - both equivalence directions (`abcConjecture_iff_nat`, `abcConjectureNat_iff_finite`, `abcConjecture_iff_finite`),
   - strict (`AbcConjectureFinite`) vs non-strict (`AbcConjecture.finite_le`) exception statements.
4. **Commit cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/atlas-clean-59229`** (amend the single commit on `origin/main` using `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`).
5. **Verify ALL checks (unset `GIT_AUTHOR_*`/`GIT_COMMITTER_*` during `preflight`!):**
   - `lake build MathlibExt.NumberTheory.AbcConjecture MathlibExt.NumberTheory.ErdosPowerfulFromAbc MathlibExtTest.NumberTheory.AbcConjecture` (`0` errors, `0` warnings!)
   - `scripts/check.sh preflight` (`rc=0`)
   - `scripts/graph/fragments.py check --base origin/main` (`0` problems)
   - `scripts/checks/check_quoted_passages.py --enforce` (`rc=0`)
   - `scripts/checks/check_public_references.py` on the commit range with the new PR title, body, and branch (`0` findings)
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/DRAFT_ATLAS_59229_REPLY.md` (`rc=0`, `0` failures, `0` warnings!)
   - Print the new `sha256sum` of `library/MathlibExt/NumberTheory/AbcConjecture.lean`.
   - **DO NOT push yet.**

Write a concise update report (`<= 30` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_ATLAS_59229_FIX3.md`
with exact local HEAD SHA, new `AbcConjecture.lean` SHA-256, and all check results.
