# Vibe Flash Ping-Pong Critic + math0 PR Shipper: Axiomatic Shtuka-First, Laver Linearization & Arithmetic Tensor Complexity Bedrock (`META-03`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta03_shtuka_laver_tensor_bedrock`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `META03_SHTUKA_LAVER_TENSOR_BEDROCK_REPORT.md`, `ShtukaTensorBedrock.lean`, and the Python verification files in the workspace.
Write `PINGPONG_CRITIQUE_META03.md` (concise, mathematically rigorous) covering:
1. **Verification Audit**: Check every theorem & counterexample (Axiom 6 generic uniqueness recognition principle; exact test-removal criterion & global gluing obstruction; conditional tensor-rank lower bound $R \ge k \max(a,b)$; two binary algebras with identical filtered trace data yet ranks 2 vs 3; exact divisor-tower rank $\binom{K+1}{2}$; Laver-table linearization bound $R \ge 2^{m+1}-m-1$ sharp at width 2; 42 pure-`Init` Lean 4.37.1 theorems). Flag any hidden premise or scope boundary.
2. **Surgical Round-2 Amplification Targets (for Astra / Opus 5.6 ping-pong)**:
   - Can the Laver-table linearization lower bound $R \ge 2^{m+1} - m - 1$ be pushed to sharpness at width $m=3$ or connected directly to Strassen/fast-matrix-multiplication rank bounds (`Door 72` / `C09`)?
   - What exact extra invariant distinguishes the rank-2 vs rank-3 algebras that have identical filtered trace data? Does it refine the arithmetic tensor complexity lower bound in `constantterm/gln`?

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-meta03` (NEVER `/tmp`!). Create branch `feat/shtuka-laver-tensor-bedrock`.
2. Inspect existing `studies/` layout in `Foundation-0/math0` and stage ONLY clean study files into `studies/shtuka-laver-tensor-bedrock/` (include `ShtukaTensorBedrock.lean`, verification scripts, certificates/data, `lakefile.lean`, `lean-toolchain`, `SHA256SUMS`, clean `README.md`; exclude `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_META03.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! Scrub any internal IDs/host paths inside committed comments/docs (re-verify after edits!).
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run exact Python verification under `-I -B`, `-I -O -B`, `-I -B -W error` (1 pass each mode).
   - Run Lean build & fresh kernel replay via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh ShtukaTensorBedrock'`
     (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe). Delete `.lake/` and `lake-manifest.json` before `git add`.
   - Regenerate & verify `SHA256SUMS`.
5. Push branch, open PR via `gh pr create --repo Foundation-0/math0`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), confirm `headRefOid` matches local HEAD, delete `$HOME/.cache/pr_stage/math0-meta03`, and write `MATH0_META03_PR_RECEIPT.md` in the workspace.
