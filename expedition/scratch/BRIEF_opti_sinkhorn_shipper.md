# Mission: `opti-sinkhorn-shipper` — Ship Blinded-Passed `EXP-SINKHORN-JVP-EXACT` (`14/14 PASS`) to `Foundation-0/wc-opti` `main`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT load multi-GB PyTorch/HF models or touch local GPU.
- **Immutable Guard:** `DIFF_R15=0` — ZERO edits to `round_01/` through `round_05/` or existing immutable artifacts in `Foundation-0/wc-opti`!
- **Standalone Unsandboxed Commands (`SOP-20`):** Run `git -C <dir> push ...` and `gh issue comment ...` as standalone commands (no `&&`/`;`/`||`/`$(...)`).
- **Zero Leaks:** `WEIGHTS=0`, `PYCACHE=0`, `0` secrets, `0` host paths (`unix_home_path`), `0` internal IDs/auditor model names in shipped study files.

## Execution Steps
1. Locate local `Foundation-0/wc-opti` clone (`$HOME/Projects/.../wc-opti` or `git remote -v`), verify `isPrivate == true`, `git pull --ff-only origin main` (HEAD should be `57c548d` or newer).
2. Stage `$HOME/Projects/expedition/studies/sinkhorn_jvp_exact/` cleanly into `Foundation-0/wc-opti/experiments/sinkhorn_jvp_exact/` (excluding any `__pycache__`, `.lake`, temp caches; keep `README.md`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, `lean/`, Python verifiers/oracles/tests, `SHA256SUMS`).
3. Verify inside `Foundation-0/wc-opti/experiments/sinkhorn_jvp_exact/`:
   - `lake build` + `leanchecker --fresh` (`RC=0`, `144` public + `63` private Pure-`Init` thms, `0` Choice/sorry).
   - `3x -I -B` bit-identical test/verifier run (`0` asserts).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check /path/to/wc-opti/experiments/sinkhorn_jvp_exact --safety-scan --lean-audit --include-host-hygiene` (exit 0).
   - Verify `git diff --name-only origin/main` touches ONLY `experiments/sinkhorn_jvp_exact/` (`DIFF_R15=0`, `WEIGHTS=0`, `PYCACHE=0`).
4. Commit with clean message (`Add blinded-passed EXP-SINKHORN-JVP-EXACT: 144+63 Pure-Init Lean thms, gauge_free_bilinear (+1.72..+5.58 dB, 0 runtime ops), Sinkhorn_JVP_U64 (+0.94..+1.40 dB)`) and push standalone `git -C <wc-opti> push origin main`.
5. Post a concise 5–8L `[BLINDED PASS]` signpost on `Foundation-0/wc-opti#2` (standalone `gh issue comment 2 --repo Foundation-0/wc-opti --body-file ...`) summarizing for `@43therean`: commit SHA, `144` public + `63` private Pure-`Init` Lean thms (`leanchecker --fresh RC=0`), `gauge_free_bilinear` (`+1.72/+3.87/+5.58 dB` at 0 extra runtime ops), `Sinkhorn_JVP_U64` (`+1.40/+0.94 dB` over `D^*+U_64`), and `gvisor` `O_DIRECTORY|O_NOFOLLOW` fix (`57c548d`, `199/199` mutate) already live on `main`! (Zero host paths/secrets/internal IDs.)
6. Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, commit SHA + issue comment URL + `DIFF_R15=0` + `audit-check 0`) + `swarm_wait(since=<head>)` in the same final turn!
