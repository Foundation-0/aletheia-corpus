# Surgical Resume-Finish & PR Ship: Opus Strike 2 (Laver A_3 Tensor Rank Bounds)

## Existing Completed Work on Disk
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor`
- The previous run recovered and wrote almost everything before hitting turn_limit:
  - `lean/Full_fixed.lean` (28 KB: complete generic pure-`Init` tensor-rank framework `CP.rot`/`CP.swap`/`CP.pre`/`eliminate`/`pivot`/`flat_lower`/`kill` PLUS the Laver `A_3` layer `lv_recursion`, etc.)
  - `explore/verify_exact.py`, `explore/verify_stages.py`, `explore/laver.py`, `explore/intdecomp.py`, `explore/r13_s9.txt`

## Steps (Fast Compile, Exact Zero-Float 3x R4, `apros` Gate & Ship to `Foundation-0/math0`)
1. **Verify Exact Zero-Float Python Verifier (`3x R4`):**
   - Inspect `explore/verify_exact.py` and `explore/verify_stages.py` (note `python3 -I -B` strips script dir from `sys.path`, so package a single self-contained zero-float Python script `verify_laver_a3_tensor_rank.py` with zero external relative imports and zero bare `assert`s!).
   - Confirm exact Laver $A_3$ bounds (exact certified lower bound AND exact certified rational/integer upper bound if verified identically `== 0` in `int`/`Fraction`; never claim a float approximation as exact!).
   - Pass 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout).
2. **Compile & Certify `LaverTensorRank.lean` (Pure-`Init` Lean 4.37.1):**
   - Test `lean/Full_fixed.lean` under Lean 4.37.1 (`leanprover/lean4:v4.37.1`), fix any remaining proof/compile error, rename cleanly to `LaverTensorRank.lean`, and verify:
     - imports ONLY `Init`, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`.
     - under `flock` on `$HOME/.cache/aletheia-pools/lean.lock`, `lake build` RC=0 AND `$HOME/.local/bin/leanchecker --fresh LaverTensorRank` RC=0!
3. **Stage, `apros`-Gate & Open PR on `Foundation-0/math0`:**
   - Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/math0_opus_s02` (NEVER `/tmp`), create branch `feat/laver-a3-tensor-rank-bounds`, place clean files under `studies/laver-a3-tensor-rank-bounds/` (ZERO `.lake/`, `lake-manifest.json`, `*.olean`, `__pycache__`, `*.log`, or `pr_title.txt`/`pr_body.md` in git!).
   - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` RC=0.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, PR title, and PR body (`0/0` failures/warnings; zero em dashes, zero `@`-mentions, zero internal IDs/host paths/model names; end PR body with automated-workflow note).
   - Commit, push, open PR via `gh pr create`, verify live `headRefOid` & live PR body `apros` check, delete `$HOME/.cache/pr_stage/math0_opus_s02`, and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor/MATH0_OPUS_S02_PR_RECEIPT.md`.
