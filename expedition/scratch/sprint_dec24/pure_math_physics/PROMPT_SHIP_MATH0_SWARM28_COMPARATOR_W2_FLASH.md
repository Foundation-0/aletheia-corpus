# Fast-Ship PR Task: `Foundation-0/math0` — Three Complete Mathematical Proofs for `FiniteCongruenceGraph`, `GaussianFiniteEntropy` (Optimal `n >= 3` + 4096-Leaf `n = 2` Obstruction) & `EuclideanRamseyNine` (7-Point Strengthening)
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_comparator_wave2`
Target repo: `Foundation-0/math0` (public org repo — fast-ship directly!).
Target folder: `studies/comparator-wave2-congruence-entropy-ramsey/`
Branch: `studies/comparator-wave2-congruence-entropy-ramsey`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Inspect the source directory (`ls -la`, read the receipt `.md` and the theorem summaries) to see the exact 6 deliverable files (DO NOT copy upstream `./refs/` `.lean`/`.json` files into the PR repo; copy ONLY our 6 authored study deliverables: primary proofs `.md`, primary verifier `.py`, independent audit `.md`, independent verifier `.py`, recursive why-peel `.md`, and receipt `.md`!).
3. Fresh-clone `https://github.com/Foundation-0/math0.git` to `/tmp/ship_math0_comparator_w2` (depth 1). Create branch `studies/comparator-wave2-congruence-entropy-ramsey` from `main`.
4. Copy the 6 authored deliverable files into `studies/comparator-wave2-congruence-entropy-ramsey/`. Rename any `SOP27_` prefix to `RECURSIVE_WHY_PEEL_` if present.
5. CRITICAL CHECK ON BOTH `.py` VERIFIERS: check whether either `.py` file opens `./refs/ComparatorChallenges/...`! If it requires `./refs/...` only for verbatim line-pin checks, make those upstream-source line-pin checks cleanly optional (skipping gracefully when `./refs/` is absent, OR running them when `--refs-dir` is passed) so that BOTH verifiers run 100% standalone inside the cloned `math0` PR folder with RC=0, `0 B` stderr, `PYCACHE=0`, and byte-identical 3-mode stdout! DO NOT alter any mathematical proof/certificate check!
6. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact breakthroughs: complete proof of `FiniteCongruenceGraph.graph_criterion`; optimal threshold proof of `GaussianFiniteEntropy.finite_expected_regularization` for all `n >= 3` plus exact 4,096-leaf `n = 2` obstruction; complete proof of `EuclideanRamseyNine` strengthened to 7 points; dual zero-shared-code exact `int`/`Fraction` verifiers; explicit `uncompiled_source` note for Lean blueprints since no proof-assistant build was run; retain `openai/math` strictly as upstream provenance).
7. Scrub EVERY staged `.md` and `.py` file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `SOP27`, `Track S`, `EXP-Q`, `Swarm #`, `SWARM_`, `KG-`, `CS-<digit>`, `AUDIT-`, `BLITZ`)
   - ZERO model/vendor/CLI names
   - ZERO em/en dashes (`—`, `–`) in prose/markdown.
8. Run 3-mode verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH staged `.py` verifiers inside the staged folder: confirm RC=0, `0 B` stderr, `PYCACHE=0`, and byte-identical stdout!
9. Generate `SHA256SUMS.txt` over all staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
10. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
11. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `Foundation-0/math0` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_math0_comparator_w2`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_MATH0_SWARM28_COMPARATOR_W2_PR_RECEIPT.md` with PR URL, commit SHA, stdout SHA-256 digests, and verified counts!
