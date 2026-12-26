# Post PI-Approved 3rd-Party PRs: `project-89/coherence-llm` (#3) & `evaccorp/marsmv4` (`SOP-23` + `SOP-24`)

**PI Explicit Approval:** Raz approved posting BOTH held 3rd-party PR sets on 2026-12-26 (`"3) post them"`).
**Strict Rules:** CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), ZERO GPU, ZERO `lake build`, ZERO Claude (`H4=0`). Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!

## Part A — `project-89/coherence-llm` Revised PR #3 (MonoidFold Prefix Causality)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/OPENED_PRS_RECEIPT.md` and `pr_gate_evidence/revision/` (where the revised first-query patch ALREADY passed blinded audit, `3x` R4 CPU matrix, hygiene, and `apros --dupes 0/0`!).
2. Check live `gh pr list --repo project-89/coherence-llm --state all` and `origin/main` SHA to confirm upstream `main` compatibility (rebase cleanly if needed and re-run `3x` R4 CPU witnesses + pytest!).
3. Ensure the PR body adheres strictly to `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: plain engineering language, zero em-dashes, zero internal IDs (`LPI-*`, `SOP-*`, `R4`, `H4`, `#8xxx`), zero host `/home/` paths, zero `@`-mentions of maintainers, concrete before/after witness & test summary, ending with the exact required blockquote:
   `> Automated posting by agentic team with human oversight.`
   Run `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py --dupes <body.md>` -> require `0` errors / `0` warnings!
4. Push clean branch `fix/monoid-fold-prefix-causality` to fork `ahrazzle/coherence-llm`, open PR via `gh pr create --repo project-89/coherence-llm --head ahrazzle:fix/monoid-fold-prefix-causality ...`, then re-fetch live PR body (`gh pr view ... --json body --jq .body`) and run `verify_apros_gate.py --dupes` on the live fetched body (`0/0` PASS!). Clean up temp worktree after push.

## Part B — `evaccorp/marsmv4` (`MITNC-1.0`, Verified CPU Bug-Fix PRs)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_marsmv4/{FINDINGS.md,PR_CANDIDATES.md}` and inspect `evidence/patches/`.
2. Check live `evaccorp/MarsMV4` (`gh repo view evaccorp/MarsMV4`, `gh pr list --repo evaccorp/MarsMV4 --state all`, current `master` SHA vs pinned `420e29b58196f2a6270bd178c97a2411ea9bc08f`).
3. Verify `MITNC-1.0` compliance (preserve upstream `LICENSE` and notices; zero redistribution of licensed/external weights or datasets; state clearly that all tests are CPU-verified and CUDA/Metal accelerator execution was not run).
4. Run a fast **blinded independent non-Claude audit** of the 6 patches via `ext_worker_run.py --cli opencode --model opencode/deepseek-v4.1-flash-free --read-only` (or `--cli commandcode --model tencent/hy4.1-flash --read-only`, ZERO model/vendor names in prompt, ZERO Claude!) checking minimality, correctness, zero unintended changes, and zero regressions (`PASS` required for every patch before opening its PR!).
5. Fork `evaccorp/MarsMV4` to `ahrazzle/MarsMV4` (`gh repo fork evaccorp/MarsMV4 --clone=false` if not already forked). Work in a fresh isolated clone under `/tmp/marsmv4_pr_stage` (removed when done!).
6. Open clean, minimal, well-scoped PRs (either atomic PRs per independent fix or cleanly grouped by subsystem if closely coupled — prefer independent atomic PRs for Ranks 1–3 [`05-trainer-batch-domain.patch`, `01-int8-parity.patch`, `02-decoupled-decay.patch`] and clean atomic PR(s) for Ranks 4–6 if all pass blinded audit & `3x` R4 CPU tests cleanly!).
7. Every PR body MUST pass `verify_apros_gate.py --dupes` (`0/0`), carry `0` internal IDs/host paths/secrets/em-dashes/self-pings, end with `> Automated posting by agentic team with human oversight.`, and be re-fetched live after `gh pr create` and re-verified with `verify_apros_gate.py --dupes` (`0/0` PASS!).

## Part C — Receipt & Queue Update
- Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with all opened live PR URLs and head commit SHAs.
- Write a concise `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/POST_3P_PRS_RECEIPT.md`. Do NOT touch `AUDIT_LOG.md` or `PI_IDEAS_LEDGER.md`.
